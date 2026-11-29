"""Project both Id operands and their typed child queries from the pinned comparator."""

import argparse
import json
import subprocess
from pathlib import Path

import verify
from soundness.conversion.check import ROOT, one, read, replace, require

HERE = Path(__file__).resolve().parent


def project(source):
    s = " ".join(source.split())
    template = (HERE / "Frames.lean.in").read_text()
    for snippet in [
        "fn terms(left: TermHandle, right: TermHandle) -> Terms { Terms { left, right } }",
        "fn at(self, shared_type: TermHandle, retained: Retention<'_>) -> Query<'_> { Query { terms: self, shared_type, retained, } }",
        "fn infer(term: TermHandle, next: Work<'_>) -> Step<'_> { Step::Infer { term, next } }",
        "fn compare<'a>(query: Query<'a>, next: Option<Work<'a>>) -> Step<'a> { Step::Compare { query, next } }",
        "comparison::Step::Infer { term, next } => { pending.push(Pending::Conversion(next)); current = Operation::Infer(term); break; }",
        "comparison::Step::Compare { query, next } => { if let Some(next) = next { pending.push(Pending::Conversion(next)); } current = Operation::Convert(query); break; }",
        "comparison::Step::Complete(equal) => { value = JudgmentValue::Converted(equal) }",
        "Some(Pending::Conversion(work)) => { match work.resume(arena, &mut context, value, budget)?",
        "None => return Ok(value)",
        "let next = match tail { TypeTail::Return => None, tail => Some(Self::TypesCompared { tail, retained }), };",
    ]:
        require(source, snippet)
    pat = r"Term::Id \{ ty: (\w+), left: (\w+), right: (\w+), \}"
    values = one(
        s,
        r"\( "
        + pat
        + ", "
        + pat
        + r", \) => type_comparison\( terms\((\w+), (\w+)\), TypeTail::Identity \{ carrier: (\w+), left: terms\((\w+), (\w+)\), right: terms\((\w+), (\w+)\), \}, retained, \)",
    )
    op = dict(
        zip(
            values[:6],
            ("l.carrier", "l.left", "l.right", "r.carrier", "r.left", "r.right"),
            strict=True,
        )
    )

    def pair(x, y):
        return f"⟨{op[x]}, {op[y]}⟩"

    lc, rc, carrier, ll, rl, lr, rr = values[6:]
    sort = one(
        s,
        r"Self::TypeSort \{ types, tail, retained, \} => \{ let sort = inferred_sort\( arena, context, (types\.\w+), value.require_inferred\(\), budget, \)\?; let shared = arena.insert\(Term::Sort\(sort\)\);",
    )
    inferred = one(
        s,
        r"fn type_comparison\(types: .*?-> Step<'_> \{ infer\( (types\.\w+), Work::TypeSort \{ types, tail, retained, \}, \) \}",
    )
    typepol = one(s, r"compare\(types.at\(shared, (retained|&expand_all)\), next\)")
    stop, refusal = one(
        s,
        r"Self::TypesCompared \{ tail, retained \} => \{ if (!?)value.require_converted\(\) \{ return Ok\(Step::Complete\((true|false)\)\); \}",
    )
    child = one(
        s,
        r"TypeTail::Identity \{ carrier, left, right, \} => compare\( (left|right).at\((carrier|left\.left|right\.right), (retained|&expand_all)\), Some\(Self::ThenCompare\((left|right).at\((carrier|left\.left|right\.right), (retained|&expand_all)\)\)\), \)",
    )
    invert, last_false = one(
        s,
        r"Self::ThenCompare\(query\) => \{ if (!?)value.require_converted\(\) \{ compare\(query, None\) \} else \{ Step::Complete\((true|false)\) \} \}",
    )

    def policy(x):
        return "policy" if x == "retained" else "0"

    fields = {
        "TYPES": pair(lc, rc),
        "CARRIER": op[carrier],
        "LEFT": pair(ll, rl),
        "RIGHT": pair(lr, rr),
        "INFER": inferred,
        "SORT": sort,
        "TYPERET": policy(typepol),
        "CARRIERSTOP": stop + "yes",
        "REFUSAL": refusal,
        "FIRST": child[0],
        "FIRSTTYPE": child[1],
        "FIRSTRET": policy(child[2]),
        "LAST": child[3],
        "LASTTYPE": child[4],
        "LASTRET": policy(child[5]),
        "NEXT": invert + "ok",
        "ENDREFUSAL": last_false,
    }
    for k, v in fields.items():
        template = replace(template, "@@" + k + "@@", v)
    return template


def compiled(compiler, out):
    manifest = out / "Cargo.toml"
    kernel = (
        compiler.resolve()
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical"
    )
    manifest.write_text(
        '[package]\nname="omega-id-conversion"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="id-conversion"\npath='
        + json.dumps((HERE / "Probe.rs").as_posix())
        + "\n[dependencies]\nmathematical-kernel={path="
        + json.dumps(kernel.as_posix())
        + "}\n",
        encoding="utf-8",
    )
    flags = [
        "--offline",
        "--manifest-path",
        manifest,
        "--target-dir",
        ROOT / "receiver/target",
    ]
    verify.run(["mbx", "clippy", *flags, "--all-targets", "--", "-D", "warnings"])
    result = verify.run(["mbx", "run", *flags])
    (out / "kernel.log").write_text(result, encoding="utf-8")


def check(lean, compiler, out):
    source = read(compiler)["typing.rs"]
    out.mkdir(parents=True, exist_ok=True)
    for name, rust in [
        ("identity", source),
        *[(name, replace(source, before, after)) for name, before, after in CONTROLS],
    ]:
        path = out / (name + ".lean")
        path.write_text(project(rust), encoding="utf-8")
        result = subprocess.run(
            [
                lean,
                "-DwarningAsError=" + ("true" if name == "identity" else "false"),
                path,
            ],
            check=False,
            capture_output=True,
            encoding="utf-8",
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if name == "identity":
            expected_axioms = {
                f"'Omega.IdConversion.{n}' {axioms}"
                for n, axioms in [
                    ("trace_exact", "does not depend on any axioms"),
                    ("family_congruence", "does not depend on any axioms"),
                    *[
                        (n, "depends on axioms: [propext, Quot.sound]")
                        for n in [
                            "accepted_children",
                            "accepted_semantics",
                            "accepted_identity_type",
                        ]
                    ],
                ]
            }
            if result.returncode or set(report.splitlines()) != expected_axioms:
                raise RuntimeError(report)
        elif (
            not result.returncode
            or "Tactic `rfl` failed" not in report
            or f"{name}.lean:" not in report
            or report.count("error:") != 1
        ):
            raise RuntimeError(
                f"expected the exact trace theorem to reject {name}:\n{report}"
            )
    compiled(compiler, out)


CONTROLS = [
    (
        "compare_carrier_to_itself",
        "terms(lt, rt),\n                    TypeTail::Identity",
        "terms(lt, lt),\n                    TypeTail::Identity",
    ),
    (
        "infer_right_carrier",
        "types.left,\n                Work::TypeSort",
        "types.right,\n                Work::TypeSort",
    ),
    ("right_carrier_for_endpoints", "carrier: lt,", "carrier: rt,"),
    ("cross_endpoints", "left: terms(ll, rl),", "left: terms(ll, rr),"),
    (
        "skip_left_endpoint",
        "left.at(carrier, retained),",
        "right.at(carrier, retained),",
    ),
    (
        "repeat_left_endpoint",
        "ThenCompare(right.at(carrier, retained))",
        "ThenCompare(left.at(carrier, retained))",
    ),
    (
        "lose_type_policy",
        "compare(types.at(shared, retained), next)",
        "compare(types.at(shared, &expand_all), next)",
    ),
    (
        "lose_first_policy",
        "left.at(carrier, retained),",
        "left.at(carrier, &expand_all),",
    ),
    (
        "lose_endpoint_policy",
        "ThenCompare(right.at(carrier, retained))",
        "ThenCompare(right.at(carrier, &expand_all))",
    ),
    (
        "continue_after_failed_carrier",
        "Self::TypesCompared { tail, retained } => {\n                        if !value.require_converted()",
        "Self::TypesCompared { tail, retained } => {\n                        if value.require_converted()",
    ),
    (
        "accept_failed_first",
        "Self::ThenCompare(query) => {\n                        if value.require_converted()",
        "Self::ThenCompare(query) => {\n                        if !value.require_converted()",
    ),
]

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--out", type=Path, default=ROOT / ".out/id-conversion")
    args = p.parse_args()
    check(args.lean, ROOT / ".omega", args.out)
