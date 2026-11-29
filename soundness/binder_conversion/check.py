"""Check the order, scope and operands of recursive Pi/Sigma conversion."""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

from soundness.binder_conversion.leaves import leaf_source
from soundness.conversion.check import ROOT, one, read, replace, require

HERE = Path(__file__).resolve().parent


def script(source):
    s = " ".join(source.split())
    template = (HERE / "Frames.lean.in").read_text(encoding="utf-8")

    def fill(tag, value):
        nonlocal template
        template = replace(template, f"@@{tag}@@", value)

    # These constructors and the driver are shared by multiple comparison rules.
    # Refuse a new shape instead of silently dropping a continuation.
    for expression in (
        "fn terms(left: TermHandle, right: TermHandle) -> Terms { Terms { left, right } }",
        "Step::Infer { term, next }",
        "Step::Compare { query, next }",
        "comparison::Step::Complete(equal) => { value = JudgmentValue::Converted(equal) }",
        "Some(Pending::Conversion(work)) => { match work.resume(arena, &mut context, value, budget)?",
        "None => return Ok(value)",
    ):
        if expression not in s:
            raise ValueError(f"Review binder conversion dispatch: {expression}")
    require(
        source,
        "fn at(self, shared_type: TermHandle, retained: Retention<'_>) -> Query<'_> { Query { terms: self, shared_type, retained, } }",
    )
    fill("AT", "⟨pair, shared, retained⟩")
    instruction = one(
        s,
        r"fn type_comparison\(types: .*?-> Step<'_> \{ infer\( (types\.\w+), Work::TypeSort \{ types, tail, retained, \}, \) \}",
    )
    fill(
        "TYPE_COMPARISON",
        f".infer {instruction} (.typeSort types domain codomains retained)",
    )
    binder = r"Term::(Pi|Sigma) \{ domain: (\w+), codomain: (\w+), \}"
    pair = r"\( " + binder + ", " + binder + r", \)"
    matches = one(
        s,
        pair
        + r" \| "
        + pair
        + r" => type_comparison\( terms\((\w+), (\w+)\), TypeTail::Binders \{ domain: (\w+), codomains: terms\((\w+), (\w+)\), \}, retained, \)",
    )
    arms = []
    for start in (0, 6):
        k, a, b, j, c, d = matches[start : start + 6]
        names = dict(zip((a, b, c, d), ("ld", "lc", "rd", "rc"), strict=True))
        if len(names) != 4:
            raise ValueError("Overlapping binder operands")
        x, y, dom, l, r = [names[v] for v in matches[12:]]
        arms.append(
            f"| .{k.lower()}, .{j.lower()} => some (typeComparison ⟨{x},{y}⟩ {dom} ⟨{l},{r}⟩ retained)"
        )
    fill("BEGIN", "\n  ".join(arms))
    require(
        source,
        "comparison::Step::Infer { term, next } => { pending.push(Pending::Conversion(next)); current = Operation::Infer(term); break; }",
    )
    fill("INFER_PUSH", ".later next :: stack")
    require(
        source,
        "comparison::Step::Compare { query, next } => { if let Some(next) = next { pending.push(Pending::Conversion(next)); } current = Operation::Convert(query); break; }",
    )
    fill(
        "COMPARE_PUSH",
        "match next with | some w => Frame.later w :: stack | none => stack",
    )
    # Each child comparison runs its own Convert scope frame. Its callback
    # represents the result after that frame restores the child's entry scope.
    require(
        source,
        "Operation::Convert(query) => { pending.push(Pending::ConversionScope { prefix: context.bindings.len(), }); pending.push(Pending::Conversion(comparison::Work::SharedSort(query))); current = Operation::Infer(query.shared_type); continue; }",
    )
    require(
        source,
        "Some(Pending::ConversionRight { query, shared_sort }) => { value.require_checked(); pending.push(Pending::ConversionScope { prefix: context.bindings.len(), });",
    )
    fill("PREFIX", "scope.length")
    restored = one(
        s,
        r"Some\(Pending::ConversionScope \{ prefix \}\) => \{ let equal = value.require_converted\(\); context.bindings.truncate\((prefix|0)\); value = JudgmentValue::Converted\(equal\); \}",
    )
    fill("RESTORE", "scope.take " + ("n" if restored == "prefix" else "0"))
    for tag, item in (("DOMAIN", "types"), ("BODY", "codomains")):
        operand = one(
            s,
            rf"let sort = inferred_sort\( arena, context, ({item}\.\w+), value.require_inferred\(\), budget, \)\?; let shared = arena.insert\(Term::Sort\(sort\)\);",
        )
        fill(tag + "_SORT", operand)
        if item == "types":
            require(
                source,
                "let next = match tail { TypeTail::Return => None, tail => Some(Self::TypesCompared { tail, retained }), };",
            )
        pair, shared, policy = one(
            s,
            rf"compare\(({item})\.at\((shared), (retained|&expand_all)\), "
            + ("next" if item == "types" else "None")
            + r"\)",
        )
        fill(
            tag + "_QUERY",
            f"atSort {pair} {shared} " + ("retained" if policy == "retained" else "0"),
        )
    guard, refusal = one(
        s,
        r"Self::TypesCompared \{ tail, retained \} => \{ if (!?)value.require_converted\(\) \{ return Ok\(Step::Complete\((true|false)\)\); \}",
    )
    fill("STOP", "!equal" if guard else "equal")
    fill("REFUSAL", refusal)
    bound, operand = one(
        s,
        r"TypeTail::Binders \{ domain, codomains \} => \{ context.bindings.push\((domain|codomains\.\w+)\); infer\( (codomains\.\w+), Self::BinderCodomainSort \{ codomains, retained, \}, \) \}",
    )
    fill("EXTEND", f"scope ++ [{bound}]")
    fill("BODY_INFER", operand)
    return template


def check(lean, compiler, out):
    sources = read(compiler)
    source = sources["typing.rs"]
    out.mkdir(parents=True, exist_ok=True)

    def run(name, rust, valid):
        path = out / (name + ".lean")
        path.write_text(script(rust), encoding="utf-8")
        result = subprocess.run(
            [lean, "-DwarningAsError=true", path],
            check=False,
            capture_output=True,
            encoding="utf-8",
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if valid:
            if (
                result.returncode
                or "'Omega.BinderFrames.continuation_exact' depends on axioms: [propext, Quot.sound]"
                not in report.splitlines()
            ):
                raise ValueError(report)
        elif (
            not result.returncode
            or "unsolved goals" not in report
            or "continuation_exact" not in report
        ):
            raise ValueError(
                f"Expected the continuation theorem to fail in {name}:\n{report}"
            )

    run("Frames", source, True)
    for name, old, new in (
        ("wrong_domain", "terms(ld, rd)", "terms(ld, ld)"),
        ("wrong_codomain", "codomains: terms(lc, rc)", "codomains: terms(rc, lc)"),
        (
            "wrong_scope",
            "domain: ld,\n                        codomains:",
            "domain: rd,\n                        codomains:",
        ),
        (
            "skip_failed_domain",
            "Self::TypesCompared { tail, retained } => {\n                        if !value.require_converted()",
            "Self::TypesCompared { tail, retained } => {\n                        if value.require_converted()",
        ),
        (
            "wrong_codomain_sort",
            "context,\n                            codomains.left,",
            "context,\n                            codomains.right,",
        ),
        (
            "drop_retention",
            "compare(codomains.at(shared, retained), None)",
            "compare(codomains.at(shared, &expand_all), None)",
        ),
        (
            "discard_outer_scope",
            "let equal = value.require_converted();\n                        context.bindings.truncate(prefix);",
            "let equal = value.require_converted();\n                        context.bindings.truncate(0);",
        ),
    ):
        run(name, replace(source, old, new), False)
    composition(lean, out, sources)


def composition(lean, out, sources):
    out = out.resolve()
    env = dict(os.environ, LEAN_PATH=str(out))

    def invoke(name, build=False):
        cmd = [lean, "-DwarningAsError=true"]
        if build:
            cmd.extend(["-o", name + ".olean"])
        result = subprocess.run(
            [*cmd, name + ".lean"],
            check=False,
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf-8",
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        return result.returncode, report

    shutil.copyfile(
        HERE.parent / "binder_semantics" / "BinderSemantics.lean",
        out / "BinderSemantics.lean",
    )
    for name in ("Frames", "BinderSemantics"):
        rc, report = invoke(name, True)
        if rc or "sorryAx" in report:
            raise RuntimeError(report)
    src = (HERE / "Composition.lean").read_text(encoding="utf-8")
    (out / "Composition.lean").write_text(src, encoding="utf-8")
    rc, report = invoke("Composition", True)
    for theorem in (
        "accepted_children",
        "formed_result",
        "total_agreement",
        "run_derives",
        "run_sound",
    ):
        if (
            rc
            or f"'Omega.BinderComposition.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            not in report.splitlines()
        ):
            raise RuntimeError(report)
    # A model that refuses all compound terms would satisfy soundness vacuously.
    # Agreement for total backends must reject that change.
    mutant = replace(
        src,
        "let child : Child := fun g q =>",
        "let child : Child := fun g q =>\n    if g = scope then none else",
    )
    (out / "RefuseBinders.lean").write_text(mutant, encoding="utf-8")
    rc, report = invoke("RefuseBinders")
    if (
        not rc
        or "unsolved goals" not in report
        or not any(
            "'Omega.BinderComposition.formed_result' depends on axioms:" in line
            and "sorryAx" in line
            for line in report.splitlines()
        )
    ):
        raise RuntimeError(
            "Expected unconditional refusal to break agreement:\n" + report
        )
    shutil.copyfile(
        HERE.parent / "levels" / "UniverseLevels.lean", out / "UniverseLevels.lean"
    )
    rc, report = invoke("UniverseLevels", True)
    if rc or "sorryAx" in report:
        raise RuntimeError(report)
    (out / "Leaves.lean").write_text(leaf_source(sources), encoding="utf-8")
    rc, report = invoke("Leaves")
    for theorem in ("vector_sound", "heads_sound", "concrete_binders"):
        if (
            rc
            or f"'Omega.BinderLeaves.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            not in report.splitlines()
        ):
            raise RuntimeError(report)
    for label, before, after, failed in (
        (
            "RepeatLeftVariable",
            "Step::Complete(left == right)",
            "Step::Complete(left == left)",
            "heads_sound",
        ),
        (
            "RepeatLeftUniverse",
            "|(left, right)| levels_equal(left, right)",
            "|(left, right)| levels_equal(left, left)",
            "vector_sound",
        ),
        (
            "IgnoreDeclaration",
            "left == right\n                        && ll.len()",
            "left == left\n                        && ll.len()",
            "heads_sound",
        ),
    ):
        mutation = {
            **sources,
            "typing.rs": replace(sources["typing.rs"], before, after),
        }
        (out / (label + ".lean")).write_text(leaf_source(mutation), encoding="utf-8")
        rc, report = invoke(label)
        if not rc or not any(
            f"'Omega.BinderLeaves.{failed}' depends on axioms:" in line
            and "sorryAx" in line
            for line in report.splitlines()
        ):
            raise RuntimeError(f"Expected {label} to fail in {failed}:\n{report}")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--lean", required=True)
    args.add_argument("--out", type=Path, default=ROOT / ".out" / "binder-conversion")
    options = args.parse_args()
    check(options.lean, ROOT / ".omega", options.out)
