"""Check the branch and every induction hypothesis selected by native recursor reduction."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.conversion.check import ROOT, one, replace, require
from soundness.levels.check_rust import VERUS
from soundness.verus_run import verify_case
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
SOURCE = (
    "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/inductive.rs"
)
BLOB = "177445a1803275878c50431b3b83aeb53864743c"


def source(compiler):
    for args, expected in (
        (["rev-parse", "HEAD"], (ROOT / "omega-revision").read_text().strip()),
        (["rev-parse", "HEAD:" + SOURCE], BLOB),
        (["hash-object", "--path", SOURCE, SOURCE], BLOB),
    ):
        if (
            subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
            != expected
        ):
            raise ValueError(f"Review the native recursor source for {args}")
    return (compiler / SOURCE).read_text(encoding="utf-8")


def operations(raw):
    text = one(raw, r"pub\(crate\) fn reduce_recursor\((.*?^\})")
    for expression in (
        "let np = recursor.num_params; let nm = recursor.num_mutual; let nc = recursor.num_minors; let prefix_len = np + nm + nc;",
        "let mut target_prefixes: Vec<Option<TermHandle>> = vec![None; nm];",
        "for rec_field in &rule.recursive_fields { let j = rec_field.field_index; let r = rec_field.arg_binders.len();",
        "let target_m = rec_field.target_inductive;",
        "let mut prefix = arena.insert(Term::Constant { declaration: target_rec_decl, levels: rec_levels.to_vec(), });",
        "let mut subst_args = Vec::with_capacity(np + j); subst_args.extend_from_slice(params);",
        "Ok(result)",
    ):
        require(text, expression)

    # On the secondary prefix fold the only renamed locals are its accumulator and item.
    def fold(loop, accumulator, item):
        fun, arg = one(
            text,
            loop
            + r"\s*"
            + accumulator
            + r" = arena.insert\(Term::Apply \{\s*function: (\w+),\s*argument: (\w+),\s*\}\);\s*\}",
        )
        names = {accumulator: "result", item: "items[i]"}
        return names[fun] + "," + names[arg]

    fold_fields = fold(r"for &field in ctor_fields \{", "result", "field")
    fold_prefix = fold(r"for &arg in &rec_args\[\.\.\w+\] \{", "prefix", "arg")
    if fold_fields != fold_prefix:
        raise ValueError("The two application folds implement different operand orders")
    ops = {
        "FOLD": fold_fields,
        "PARAM_END": one(text, r"let params = &rec_args\[\.\.(\w+)\];"),
        "MINOR_START": one(
            text, r"let minors = &rec_args\[([^\[\]]+)\.\.prefix_len\];"
        ),
        "LEVEL_END": one(
            text,
            r"let inductive_levels = &rec_levels\[\.\.(recursor\.inductive_level_arity as usize|rec_levels\.len\(\))\];",
        ).replace("recursor.", "r."),
        "RULE_INDEX": one(text, r"let rule = &recursor.rules\[(\w+)\];"),
        "MINOR_INDEX": one(text, r"let mut result = minors\[(\w+)\];"),
        "READ_TARGET": one(
            text, r"let base_prefix = match target_prefixes\[(\w+)\]"
        ).replace("target_m", "target"),
        "SEED": one(text, r"target_prefixes\[(.*?)\] = rec_prefix;").replace(
            "recursor.", "r."
        ),
        "WRITE_TARGET": one(
            text, r"target_prefixes\[(\w+)\] = Some\(prefix\);"
        ).replace("target_m", "target"),
        "TARGET_DECL": one(text, r"let target_rec_decl = ([^;]*);")
        .replace("recursor.", "r.")
        .replace("target_m", "target"),
        "ARG_END": one(text, r"for &arg in &rec_args\[\.\.(\w+)\]"),
        "FIELD": one(text, r"let field_val = ctor_fields\[(\w+)\];"),
        "PRIOR_END": one(
            text, r"subst_args.extend_from_slice\(&ctor_fields\[\.\.(\w+)\]\);"
        ),
        "APPEND_IH": ",".join(
            one(
                text,
                r"result = arena.insert\(Term::Apply \{\s*function: (\w+),\s*argument: (\w+),\s*\}\);\s*\}\s*Ok\(result\)",
            )
        ),
    }
    return ops


def project(raw):
    model = (HERE / "Assembly.rs.in").read_text(encoding="utf-8")
    for tag, value in operations(raw).items():
        model = replace(model, "@@" + tag + "@@", value)
    return model


def lean_assembly(raw):
    ops = operations(raw)
    model = (HERE / "Assembly.lean.in").read_text(encoding="utf8")
    names = {
        "r.block_base": "l.base",
        "np": "l.params",
        "nm": "l.mutual",
        "nc": "l.minors",
        "ctor_index": "ctor",
        "result": "result",
        "ih": "ih",
        "target": "target",
        "0": "0",
    }

    def expression(value):
        return re.sub(
            r"[A-Za-z_][\w.]*", lambda m: names[m[0]], value.removesuffix(" as u32")
        )

    def apply(value, accumulator, item):
        return "o.app " + " ".join(
            {accumulator: "result", item: "field"}[v] for v in value.split(",")
        )

    tags = {
        "TARGET": expression(ops["TARGET_DECL"]),
        "RULE": expression(ops["RULE_INDEX"]),
        "MINOR": expression(ops["MINOR_INDEX"]),
        "START": expression(ops["MINOR_START"]),
        "FIELDS": "fields.foldl (fun result field => "
        + apply(ops["FOLD"], "result", "items[i]")
        + ") minor",
        "APPEND": "o.app "
        + " ".join(expression(v) for v in ops["APPEND_IH"].split(",")),
    }
    for tag, value in tags.items():
        model = replace(model, "@@" + tag + "@@", value)
    return model


def change_reducer(src, before, after):
    start = src.index("pub(crate) fn reduce_recursor(")
    end = src.index("pub fn declare_inductive_family(", start)
    return src[:start] + replace(src[start:end], before, after) + src[end:]


def check_rust(verus, compiler, out):
    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError(f"Expected Verus {VERUS}")
    src = source(compiler)
    verify_case(verus, out, "rust_assembly", project(src))
    controls = [
        (
            "wrong_minor",
            "let mut result = minors[ctor_index]",
            "let mut result = minors[0]",
            "invariant not satisfied",
        ),
        (
            "wrong_rule",
            "let rule = &recursor.rules[ctor_index]",
            "let rule = &recursor.rules[0]",
            "invariant not satisfied",
        ),
        (
            "skip_motives",
            "rec_args[np + nm..prefix_len]",
            "rec_args[np..prefix_len]",
            "invariant not satisfied",
        ),
        (
            "wrong_cached_family",
            "match target_prefixes[target_m]",
            "match target_prefixes[0]",
            "postcondition not satisfied",
        ),
        (
            "forget_family",
            "(nm + nc + target_m) as u32",
            "(nm + nc + 0) as u32",
            "postcondition not satisfied",
        ),
        (
            "overwrite_first_family",
            "target_prefixes[target_m] = Some(prefix)",
            "target_prefixes[0] = Some(prefix)",
            "postcondition not satisfied",
        ),
        (
            "drop_prefix_args",
            "for &arg in &rec_args[..prefix_len]",
            "for &arg in &rec_args[..0]",
            "assertion failed",
        ),
        (
            "drop_constructor_params",
            "let params = &rec_args[..np]",
            "let params = &rec_args[..0]",
            "invariant not satisfied",
        ),
        (
            "drop_prior_fields",
            "&ctor_fields[..j]",
            "&ctor_fields[..0]",
            "assertion failed",
        ),
        (
            "wrong_recursive_field",
            "let field_val = ctor_fields[j]",
            "let field_val = ctor_fields[0]",
            "assert(next.last()==value(ih))",
        ),
        (
            "swap_hypothesis_application",
            "function: result,\n            argument: ih",
            "function: ih,\n            argument: result",
            "invariant not satisfied",
        ),
    ]
    for name, before, after, diagnostic in controls:
        verify_case(
            verus, out, name, project(change_reducer(src, before, after)), diagnostic
        )
    print(
        f"Recursor assembly passed Verus and {len(controls)} Rust-source controls.",
        flush=True,
    )


def check_lean(lean, compiler, out, hypothesis):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean {LEAN_COMMIT}")
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (out, hypothesis)),
    )
    src = source(compiler)

    def run(name, code):
        (out / (name + ".lean")).write_text(code, encoding="utf-8")
        p = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
            cwd=out,
            env=env,
            capture_output=True,
            check=False,
            encoding="utf-8",
        )
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        return p.returncode, report

    common = "propext, Quot.sound"
    axioms = {
        "Eliminator": {"supply_curry": common, "iota": "propext"},
        "Assembly": {
            "Assembly." + t: common
            for t in (
                "ordered",
                "result_exact",
                "apply_ordered",
                "child_exact",
                "map_inputs",
                "typed_reduction",
            )
        }
        | {"Assembly.nullary_binary": "propext"},
        "NatRec": {
            "NatRec." + t: "propext"
            for t in (
                "decode_numeral",
                "zero_contract",
                "succ_contract",
                "succ_minor_typed",
                "omitted_motive_universe",
            )
        }
        | {
            "NatRec." + t: common
            for t in ("computes_last", "child_evidence", "wrong_predecessor")
        },
    }
    nat = (HERE / "NatRec.lean").read_text(encoding="utf-8")
    for name, code in (
        ("Eliminator", (HERE / "Eliminator.lean").read_text(encoding="utf-8")),
        ("Assembly", lean_assembly(src)),
        ("NatRec", nat),
    ):
        status, report = run(name, code)
        if status or "sorryAx" in report:
            raise RuntimeError(report)
        for theorem, deps in axioms[name].items():
            if (
                f"'Omega.Iota.{theorem}' depends on axioms: [{deps}]"
                not in report.splitlines()
            ):
                raise RuntimeError(f"unexpected axiom report for {theorem}:\n{report}")
    for name, before, after, theorem in [
        (
            "FirstBranch",
            "let mut result = minors[ctor_index]",
            "let mut result = minors[0]",
            "result_exact",
        ),
        (
            "FirstRule",
            "let rule = &recursor.rules[ctor_index]",
            "let rule = &recursor.rules[0]",
            "result_exact",
        ),
        (
            "ReversedApplication",
            "function: result,\n            argument: ih",
            "function: ih,\n            argument: result",
            "ordered",
        ),
    ]:
        status, report = run(name, lean_assembly(change_reducer(src, before, after)))
        if not status or not re.search(
            rf"'Omega\.Iota\.Assembly\.{theorem}' depends on axioms: \[[^\]]*sorryAx",
            report,
        ):
            raise RuntimeError(
                f"Expected Lean to refuse {name} at {theorem}:\n{report}"
            )
    status, report = run(
        "WrongValue",
        replace(nat, "MotiveAt expected).succ", "MotiveAt expected).castSucc"),
    )
    if not status or not re.search(
        r"'Omega\.Iota\.NatRec\.computes_last' depends on axioms: \[[^\]]*sorryAx",
        report,
    ):
        raise RuntimeError(
            f"Expected a well-typed wrong value to invalidate computes_last:\n{report}"
        )
    print(
        "Lean checked dependent elimination, branch assembly and evaluation on every natural number.",
        flush=True,
    )


def check(lean, verus, compiler, out, hypothesis):
    from soundness.iota import binders

    check_rust(verus, compiler, out)
    check_lean(lean, compiler, out, hypothesis)
    binders.check(lean, source(compiler), out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("VERUS", "verus"))
    parser.add_argument("--lean", default="lean")
    parser.add_argument(
        "--hypothesis", type=Path, default=ROOT / ".out/iota-hypothesis"
    )
    parser.add_argument("--out", type=Path, default=ROOT / ".out" / "iota")
    args = parser.parse_args()
    check(args.lean, args.verus, ROOT / ".omega", args.out, args.hypothesis)
