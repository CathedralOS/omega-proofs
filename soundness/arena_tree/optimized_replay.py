"""Replay the optimized scheduler and check the named lambda against its caller's goal."""

import argparse
import json
from pathlib import Path

from soundness.arena_tree import arena_summary, cache_journal as journal, current_observer, scheduler_trace
from soundness.driver_flow import paired_routes
from soundness.driver_flow.mir import compile_mir
from soundness.ground.declarations import KERNEL
from soundness.strengthening.grant_consistency_check import module_runner, reject_in_theorem

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / "inference_cache"
DRIVER = HERE.parent / "driver_flow"


def fixture(capture, pairs):
    case, wrong = capture.cases["lambda"], capture.cases["wrong"]
    key, seq = journal.lean_key, journal.lean_list
    rows = case.exit.rows
    ids = list(rows)
    witness, goal = case.entry.witness, case.entry.goal
    domain, body = rows[witness][1]
    expected_domain, codomain = rows[goal][1]
    domain_check, body_check = case.comparisons

    def bounds(endpoint):
        return seq(f"({key(h)},{arena_summary.opt(b)})" for h, (b, _) in endpoint.summaries.items())

    def declaration(d):
        value = "none" if d.body is None else f"(some {key(d.body)})"
        return f"⟨{str(d.ordinary).lower()},{d.arity},{key(d.type)},{value}⟩"

    def tree(h):
        kind, args = rows[h]
        if kind in ("univ", "const"):
            return f"(.{kind} {args[0]})"
        if kind == "pi":
            return f"(.pi {tree(args[0])} {tree(args[1])})"
        raise ValueError(f"Unrepresented inferred type or subject: {rows[h]}")

    def reads(h):
        kind, args = rows[h]
        if kind in ("univ", "const"):
            return f"(.{kind} rfl)"
        if kind == "pi":
            return f"(.pi rfl {reads(args[0])} {reads(args[1])})"
        raise ValueError(f"Unrepresented read: {rows[h]}")

    def synthesis(h):
        kind, args = rows[h]
        if kind == "univ":
            return ".sort"
        if kind == "const":
            d = case.declarations[args[0]]
            body = "none" if d.body is None else f"(some {tree(d.body)})"
            return f"(.const (D:=⟨{tree(d.type)},{body}⟩) rfl)"
        if kind == "pi":
            return f"(.pi {synthesis(args[0])} .refl {synthesis(args[1])} .refl)"
        raise ValueError(f"Unrepresented inference: {rows[h]}")

    returns = [(e.bindings, e.key[1], e.result) for e in case.events if e.kind in ("hit", "after")]
    (domain_type,) = {k for bs, h, k in returns if not bs and h == domain}
    expected, actual = wrong.run.outcome.args

    def observed_events(c):
        stamps = []
        for e in c.events:
            if e.kind == "before":
                continue
            scope, subject = e.key
            result = "none" if e.result is None else f"(some {key(e.result)})"
            stamps.append(f"(.{e.kind if e.kind != 'after' else 'store'},{scope},{key(subject)},{result})")
        return seq(stamps)

    proof_cases = " | ".join(["rfl"] * len(returns))

    def physical_rows(heap):
        return seq(f"({key(h)},{arena_summary.render_row(r)})" for h, r in heap.items())

    captures = seq(
        f"⟨({seq(map(key, bs))},{key(h)},{key(k)}),{physical_rows(snapshot)}⟩"
        for (bs, h, k), snapshot in zip(returns, case.return_rows, strict=True)
    )
    types = dict.fromkeys((h, k) for _, h, k in returns)
    proofs = "\n".join(
        f"    | exact ⟨{tree(h)},{tree(k)},{reads(h)},{reads(k)},{synthesis(h)}⟩" for h, k in types
    )
    values = {
        "TRACES": scheduler_trace.render(capture.runs, pairs),
        "POSITIVE_EVENTS": observed_events(case),
        "NEGATIVE_EVENTS": observed_events(wrong),
        "GRANTED": seq(map(str, capture.grant.granted)),
        "USED": seq(map(str, capture.grant.used)),
        "MISSING": seq(map(str, capture.grant.missing)),
        "ROWS": physical_rows(rows),
        "DECLARATIONS": seq(map(declaration, case.declarations)),
        "BOUNDS": bounds(case.exit),
        "WRONG_BOUNDS": bounds(wrong.exit),
        "RETURNS": captures,
        "TYPES": proofs,
        "CASES": f"rcases member with {proof_cases}",
        "W_RANK": str(ids.index(witness)),
        "G_RANK": str(ids.index(goal)),
        "LEVEL": str(rows[domain_type][1][0]),
        "NEG_EXPECTED": key(journal.handle(expected)),
        "NEG_ACTUAL": key(journal.handle(actual)),
        "EXPECTED_TEXT": json.dumps(expected),
        "ACTUAL_TEXT": json.dumps(actual),
    }
    values.update(
        {
            n: key(h)
            for n, h in {
                "WITNESS": witness,
                "GOAL": goal,
                "DOMAIN": domain,
                "BODY": body,
                "EXPECTED_DOMAIN": expected_domain,
                "CODOMAIN": codomain,
                "DOMAIN_TYPE": domain_type,
                "BODY_TYPE": body_check.left,
                "CARRIER": domain_check.carrier,
                "BODY_CARRIER": body_check.carrier,
                "NEG_WITNESS": wrong.entry.witness,
                "NEG_GOAL": wrong.entry.goal,
            }.items()
        }
    )
    source = (HERE / "OptimizedCheck.lean.in").read_text(encoding="utf8")
    for name, value in values.items():
        source = source.replace("@@" + name + "@@", value)
    if "@@" in source:
        raise ValueError("Incomplete optimized replay fixture")
    return source


def prove(lean, out, modules, sources, capture, pairs):
    # Recompile the dependency chain rooted at this compiler's generated
    # program. The external directories supply its unchanged mathematical dependencies.
    driver = (
        "Compiled",
        "InferredHandles",
        "CompiledHandles",
        "RootCheck",
        "CallTrace",
        "ObservedHandleStep",
        "ObservedScopeStep",
        "RecordedScheduler",
        "PairedRoutes",
    )
    math = (
        "RuntimeArena",
        "SessionCache",
        "RuntimeJudgment",
        "RuntimeSignature",
        "RuntimeGrantPaths",
        "DirectLambdaReturn",
    )
    run = module_runner(lean, out, modules, compile_modules=driver + math)
    for directory, names in ((DRIVER, driver), (CACHE, math)):
        for name in names:
            source = (
                sources[name]
                if name in sources
                else (directory / (name + ".lean")).read_text(encoding="utf8")
            )
            status, report = run(name, source)
            if status or "sorryAx" in report:
                raise ValueError(report)
    source = fixture(capture, pairs)
    status, report = run("OptimizedCheck", source)
    if status or "sorryAx" in report:
        raise ValueError(report)
    usual = "propext, Classical.choice, Quot.sound"
    axioms = dict.fromkeys(
        ("all_cache_events", "same_returns", "every_return", "checked", "authorized", "wrong_goal_refused"),
        usual,
    )
    axioms.update(at_return="propext, Quot.sound", grants_reported="propext")
    for name, expected in axioms.items():
        theorem = f"Omega.Strengthening.Runtime.OptimizedCheck.{name}"
        if f"'{theorem}' depends on axioms: [{expected}]" not in " ".join(report.split()):
            raise RuntimeError(f"Unexpected proof dependencies for {theorem}")
    reject_in_theorem(
        run, source, "WrongReturnedType", "r.call.2.1 r.call.2.2", "r.call.2.1 r.call.2.1", "at_return"
    )
    return report


def check(lean, compiler, out, modules):
    compiler, out = compiler.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    kernel = compiler / KERNEL
    mir = compile_mir(compiler)
    typing = (kernel / "typing.rs").read_text(encoding="utf8")
    term = (kernel / "term.rs").read_text(encoding="utf8")
    sources, pairs = paired_routes.bundle(mir, typing, term)
    paired_routes.bundle_controls(mir, typing, term)
    capture = current_observer.run(compiler, out / "public-check")
    return prove(lean, out, modules, sources, capture, pairs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--modules", required=True, nargs="+", type=Path)
    args = parser.parse_args()
    print(check(args.lean, args.compiler, args.out, args.modules))
