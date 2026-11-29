"""Check the dependent identity function using each Rust return in its physical binder context."""

import argparse
from pathlib import Path

from soundness.arena_tree import (
    arena_summary,
    cache_journal as journal,
    open_returns_observer,
    optimized_replay,
    rust_return_rules,
    scheduler_trace,
)
from soundness.driver_flow import paired_routes
from soundness.driver_flow.mir import compile_mir
from soundness.ground.declarations import KERNEL
from soundness.strengthening.grant_consistency_check import reject_in_theorem

HERE = Path(__file__).resolve().parent


def fixture(case, pairs, *, closed=False):
    key, seq = journal.lean_key, journal.lean_list
    heap = optimized_replay.physical_rows
    module = "ClosedReturns" if closed else "OpenReturns"
    u, goal, witness = case.roots[0], case.entry.goal, case.entry.witness
    lookups = [o.lookup for o in case.opens]

    def keys(handles):
        return seq(map(key, handles))

    def snapshot(q):
        edges = seq(f"({p},{key(h)})" for _, p, h in q.edges)
        active = seq(f"({key(h)},{i})" for h, i in q.active)
        return f"⟨{key(q.subject)},{keys(q.stack)},⟨{edges},{active},{q.scope}⟩⟩"

    def shift(v):
        scope, subject = case.events[v.event].key
        return (
            f"⟨{keys(v.bindings)},{scope},{key(subject)},{key(v.output)},{key(v.stored)},"
            f"{v.index},{v.position},{v.distance},{heap(v.before)},{heap(v.after)}⟩"
        )

    if closed:
        dependent = case.roots[4]
        returns = [e for e in case.events if e.kind in ("hit", "after")]
        writer = next(i for i, e in enumerate(returns)
                      if e.kind == "after" and e.key == (0, dependent) and e.bindings == (u,))
        hit = next(i for i, e in enumerate(returns)
                   if e.kind == "hit" and e.key == (0, dependent) and e.bindings == (u, dependent))
        crossing = (HERE / "ClosedReuse.lean.in").read_text(encoding="utf8")
        metadata = case.return_summaries[writer]
        bounds = seq(f"({key(h)},{arena_summary.opt(n)})" for h, (n, _) in metadata.items())
        crossing = crossing.replace("@@DEPENDENT@@", key(dependent)).replace("@@WRITER_BOUNDS@@", bounds)
        crossing = crossing.replace("@@WRITE_INDEX@@", str(writer)).replace("@@HIT_INDEX@@", str(hit))
        inner = "identityType"
        codomain = "identityType"
    else:
        crossing = ""
        inner = "(.var 0)"
        codomain = "(.var 1)"

    values = {
        "CELLS": heap(case.exit.rows),
        "CALLER_ROWS": heap(case.wire.caller_rows),
        "OTHER_ROWS": heap(case.wire.wrong_rows),
        "CALLER_GOAL": key(case.wire.caller_goal),
        "OTHER_GOAL": key(case.wire.wrong_goal),
        "GRANTS": seq(map(str, case.wire.granted)),
        "USED": seq(map(str, case.wire.used)),
        "BASE": keys(case.base),
        "SCOPES": seq(map(snapshot, lookups)),
        "BOUNDS": seq(f"({key(h)},{arena_summary.opt(b)})" for h, (b, _) in case.exit.summaries.items()),
        "SAMPLES": optimized_replay.return_samples(case),
        "SHIFTS": seq(map(shift, case.variables)),
        "TRACE": scheduler_trace.render_run("positive", case.run, pairs),
        "WITNESS": key(witness),
        "GOAL": key(goal),
        "U": key(u),
        "MODULE": module,
        "CROSSING": crossing,
        "REQUESTED": f".pi (.univ 0) (.pi {inner} {codomain})",
        "SUBMITTED": f".lam (.univ 0) (.lam {inner} (.var 0))",
        "CHANGED": f".pi (.univ 0) (.pi {inner} (.univ 1))",
    }
    source = (HERE / "OpenReturns.lean.in").read_text(encoding="utf8")
    for name, value in values.items():
        source = source.replace("@@" + name + "@@", value)
    if "@@" in source:
        raise ValueError("Incomplete dependent identity fixture")
    return source


def check(lean, compiler, out, modules, *, closed=False):
    out, compiler = out.resolve(), compiler.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if closed:
        from soundness.arena_tree import closed_returns_observer as observer
    else:
        observer = open_returns_observer
    case = observer.run(compiler, out / "public-check")
    mir = compile_mir(compiler)
    rust_return_rules.check(mir, compiler)
    kernel = compiler / KERNEL
    typing, term = ((kernel / p).read_text(encoding="utf8") for p in ("typing.rs", "term.rs"))
    sources, pairs = paired_routes.bundle(mir, typing, term)
    extra = (
        "ScopeSession", "VariableWrites", "ScopeObservations", "ContextReturns",
        "VariableReturnRule", "ClosedFormation", "ContextFormation", "LambdaChecks",
    )
    run = optimized_replay.compile_model(lean, out, modules, sources, extra)
    source = fixture(case, pairs, closed=closed)
    module = "ClosedReturns" if closed else "OpenReturns"
    status, report = run(module, source)
    if status or "sorryAx" in report:
        raise ValueError(report)
    usual = "propext, Classical.choice, Quot.sound"
    theorems = ["binder_identity", "open_hit_writer", "physical_returns", "shift_calls",
                "at_return", "checked", "wire_request"]
    if closed:
        theorems.extend(("writer_type", "crossed_contexts"))
        reject_in_theorem(run, source, "WrongWriter", "writer.bindings = [u]", "writer.bindings = []", "crossed_contexts")
    optimized_replay.check_axioms(report, f"Omega.Strengthening.Runtime.{module}", dict.fromkeys(theorems, usual))
    reject_in_theorem(run, source, "WrongRequestedType", "∧ Checks sig .empty submitted requested :=",
                      "∧ Checks sig .empty requested submitted :=", "checked")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--modules", required=True, nargs="+", type=Path)
    parser.add_argument("--closed-dependent", action="store_true", help="Replay the dependent Pi across two caller contexts")
    args = parser.parse_args()
    print(check(args.lean, args.compiler, args.out, args.modules, closed=args.closed_dependent))
