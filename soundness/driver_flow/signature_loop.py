"""Project the compiled signature and extension entries to Lean transition tables."""

import re
from itertools import product

from soundness.driver_flow import signature_accessors
from soundness.driver_flow.mir import only
from soundness.driver_flow.signature_mir import State, execute, function, require


def analyze(mir):
    closure = function(mir, "check_from::{closure#0}")
    loop = function(mir, "check_from")
    header = loop.find("core::slice::<impl [signature::Declaration]>::len(")
    require(
        loop.targets(0) == [header]
        and [l for l in loop.blocks[0] if not l.startswith("StorageLive(")]
        == [f"goto -> bb{header};"],
        "the first and subsequent declaration iterations must enter with the same state",
    )
    capture = only(
        re.findall(
            r"^fn check_from::\{closure#0\}\(_1: &mut (\{closure@[^}]+\})",
            closure.header,
        ),
        "formation closure type",
    )
    require(
        any(
            f"= {capture} {{" in line
            for lines in loop.blocks.values()
            for line in lines
        ),
        "ordinary formation calls a different closure",
    )
    error = function(mir, "check_from::{closure#1}")
    error_type = only(
        re.findall(
            r"^fn check_from::\{closure#1\}\(_1: (\{closure@[^}]+\})", error.header
        ),
        "error closure type",
    )
    require(
        execute(error, State({"_1": "error-capture", "_2": "error"}))
        == ("at", "index", "error"),
        "incorrect row failure attribution",
    )
    actions = {}
    for has_body, sort_ok, body_ok in product((False, True), repeat=3):
        state = State(
            {"_1": "capture"}, body=has_body, sort_ok=sort_ok, check_ok=body_ok
        )
        result = execute(closure, state)
        require(result in (("Ok", "unit"), ("Err", "error")), "wrong formation return")
        actions[has_body, sort_ok, body_ok] = (state.calls, result[0] == "Ok")
    steps = {}
    for remaining, ok in product((False, True), repeat=2):
        state = State(
            dict(
                zip(
                    ("_1", "_2", "_3", "_4", "_5"),
                    ("arena", "prefix", "rows", "index", "budget"),
                )
            ),
            has_row=remaining,
            formed=ok,
            closure_type=capture,
            error_type=error_type,
        )
        result = execute(loop, state, header)
        require(
            state.calls == (["formation"] if remaining else []),
            "wrong number of row checks",
        )
        require(
            result in ("append", ("Ok", "prefix"), ("Err", ("at", "index", "error"))),
            "unknown loop result",
        )
        steps[remaining, ok] = (
            "append"
            if result == "append"
            else ("accept" if result[0] == "Ok" else "reject")
        )
    for name, initial, expected in (
        (
            "check_signature_with_attribution",
            ("arena", "rows", "budget"),
            ("arena", "empty", "rows", 0, "budget"),
        ),
        (
            "extend_signature",
            ("arena", "previous", "added", "budget"),
            ("arena", "previous", "previous-plus-added", "previous-length", "budget"),
        ),
    ):
        state = State({f"_{i}": value for i, value in enumerate(initial, 1)})
        require(
            execute(function(mir, name), state) == "delegated-result"
            and state.calls == [expected],
            f"wrong {name} entry or result",
        )
    return actions, steps


def module(mir):
    signature_accessors.check(mir)
    actions, steps = analyze(mir)
    source = [
        "namespace Omega.Strengthening.Runtime.SignatureProgram",
        "inductive Call | sort | body deriving DecidableEq",
        "inductive Step | append | accept | reject deriving DecidableEq",
        "def action : Bool → Bool → Bool → List Call × Bool",
    ]
    for inputs, (calls, success) in actions.items():
        arguments = ", ".join(str(v).lower() for v in inputs)
        events = ",".join("." + call for call in calls)
        source.append(f"  | {arguments} => ([{events}], {str(success).lower()})")
    source.append("def step : Bool → Bool → Step")
    for inputs, step in steps.items():
        source.append(
            "  | " + ", ".join(str(v).lower() for v in inputs) + " => ." + step
        )
    source.append("end Omega.Strengthening.Runtime.SignatureProgram")
    return "\n".join(source) + "\n"
