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


def fixture(case, pairs):
    key, seq = journal.lean_key, journal.lean_list
    heap = optimized_replay.physical_rows
    u, zero, one, _, goal, _, witness = case.roots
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

    def returned(bindings, subject):
        (value,) = {
            e.result for e in case.events
            if e.kind in ("hit", "after") and e.bindings == bindings and e.key[1] == subject
        }
        return key(value)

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
        "ZERO": key(zero),
        "ONE": key(one),
        "UTYPE": returned((), u),
        "LIFTED": returned((u, zero), zero),
    }
    source = (HERE / "OpenReturns.lean.in").read_text(encoding="utf8")
    for name, value in values.items():
        source = source.replace("@@" + name + "@@", value)
    if "@@" in source:
        raise ValueError("Incomplete dependent identity fixture")
    return source


def check(lean, compiler, out, modules):
    out, compiler = out.resolve(), compiler.resolve()
    out.mkdir(parents=True, exist_ok=True)
    case = open_returns_observer.run(compiler, out / "public-check")
    mir = compile_mir(compiler)
    rust_return_rules.check(mir, compiler)
    kernel = compiler / KERNEL
    typing, term = ((kernel / p).read_text(encoding="utf8") for p in ("typing.rs", "term.rs"))
    sources, pairs = paired_routes.bundle(mir, typing, term)
    extra = (
        "ScopeSession", "VariableWrites", "ScopeObservations", "ContextReturns",
        "VariableReturnRule", "ContextFormation",
    )
    run = optimized_replay.compile_model(lean, out, modules, sources, extra)
    source = fixture(case, pairs)
    status, report = run("OpenReturns", source)
    if status or "sorryAx" in report:
        raise ValueError(report)
    usual = "propext, Classical.choice, Quot.sound"
    optimized_replay.check_axioms(
        report, "Omega.Strengthening.Runtime.OpenReturns",
        dict.fromkeys(("binder_identity", "open_hit_writer", "physical_returns", "shift_calls", "at_return", "checked", "wire_request"), usual),
    )
    reject_in_theorem(run, source, "WrongBinderResult", "(k:=u)", "(k:=o)", "checked")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--modules", required=True, nargs="+", type=Path)
    args = parser.parse_args()
    print(check(args.lean, args.compiler, args.out, args.modules))
