"""Observe one closed dependent Pi inferred and reused under two different binder stacks."""

import argparse
import json
from dataclasses import replace
from pathlib import Path

from soundness.arena_tree import cache_journal as journal
from soundness.arena_tree import open_returns_observer as shared


def capture(public, observed, wire=None):
    case = shared.capture_session(public, observed)
    u, zero, one, inner, dependent, body_type, goal, body, witness = case.roots
    rows = {
        u: ("univ", (0,)),
        zero: ("var", (0,)),
        one: ("var", (1,)),
        inner: ("pi", (zero, one)),
        dependent: ("pi", (u, inner)),
        body_type: ("pi", (dependent, dependent)),
        goal: ("pi", (u, body_type)),
        body: ("lam", (dependent, zero)),
        witness: ("lam", (u, body)),
    }
    journal.require(
        case.entry.rows == rows
        and (case.entry.witness, case.entry.goal) == (witness, goal)
        and case.entry.summaries[dependent] == (0, False),
        "changed the closed dependent Pi or its stored binding requirement",
    )
    journal.require(
        f"open mismatch {dependent[0]} {dependent[1]} {u[0]} {u[1]}"
        in public.splitlines(),
        "wrong witness lost its type mismatch",
    )
    steps = [e for e in case.events if e.key[1] == dependent]
    writer, reader = (u,), (u, dependent)
    journal.require(
        [(e.kind, e.bindings) for e in steps]
        == [
            ("miss", writer),
            ("before", writer),
            ("after", writer),
            ("hit", reader),
            ("hit", writer),
            ("hit", reader),
        ],
        "the same closed Pi was not reused across different nonempty binder stacks",
    )
    handle = steps[2].result
    journal.require(
        handle is not None
        and all(e.key == (0, dependent) and e.result == handle for e in steps[1:])
        and steps[0].key == (0, dependent)
        and case.exit.rows[handle] == ("univ", (1,)),
        "closed Pi did not reuse its original physical sort handle",
    )
    journal.require(
        all(
            case.entry.rows[e.key[1]] != rows[dependent]
            for e in case.events
            if e.key[1] in case.entry.rows and e.key[0] != 0
        ),
        "dependent Pi used the open-scope map",
    )
    if wire is not None:
        receipt = shared.wire_capture(public, wire, witness, goal)
        shared.verify_request(receipt, case.entry, goal)
        case = replace(case, wire=receipt)
    return case


def control(case, measured):
    # The compiled twin selects local scope IDs for every lookup under a binder,
    # even on a closed term. It still checks the same witness and wrong-body twin.
    lines = measured.splitlines()
    rows = [journal.event(l) for l in lines if l.startswith(journal.MARK)]
    shared.journal.replay_forest(
        [l for l in lines if l.startswith((shared.scope.MARK, journal.MARK))]
    )
    u, _, _, _, d, _, _, _, _ = case.roots
    stores = [e for e in rows if e.key[1] == d and e.kind == "after"]
    journal.require(
        len(stores) == 2
        and [e.bindings for e in stores] == [(u,), (u, d)]
        and 0 < stores[0].key[0] < stores[1].key[0]
        and stores[0].result != stores[1].result
        and f"open mismatch {d[0]} {d[1]} {u[0]} {u[1]}" in lines
        and any(l.startswith("open checked ") for l in lines),
        "compiled wrong-scope control did not recompute the same closed Pi",
    )


def run(compiler, out):
    compiler, out = Path(compiler).resolve(), Path(out).resolve()
    shared.measure(compiler, out, fixture=shared.CLOSED)
    public, observed, wire, mutant = (
        (out / f"{n}.log").read_text(encoding="utf8")
        for n in ("public", "observed", "wire", "scoped-closed")
    )
    case = capture(public, observed, wire)
    control(case, mutant)
    (out / "capture.json").write_text(
        json.dumps(shared.save(case), indent=2) + "\n", encoding="utf8"
    )
    return case


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    run(args.compiler, args.out)
