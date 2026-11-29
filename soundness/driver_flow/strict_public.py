"""Recover the checked public conversion prelude, including the cached shared sort."""

import re
from pathlib import Path

from soundness.driver_flow import public_entries, sort_calls
from soundness.driver_flow.application_values import call, constructor, success
from soundness.driver_flow.handle_values import HANDLE, delivery, inputs
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.schedule import Schedule
from soundness.driver_flow.signature_mir import require
from soundness.typing.compiled_leaf import function


def public(mir):
    public_entries.check_wrappers(mir)
    predicate = function(mir, r"convertible::\{closure#0\}")
    closure = only(
        re.findall(r"_1: &(\{closure@[^}]+\})", predicate.splitlines()[0]),
        "public predicate",
    )
    promoted = only(
        re.findall(
            r"^const (convertible::promoted\[0\]: .*?^\})$",
            mir,
            re.MULTILINE | re.DOTALL,
        ),
        "public retention constant",
    )
    require(
        Graph(predicate).blocks == {0: ("_0 = const false;", "return;")}
        and Graph(promoted).origin("_0") == closure,
        "public predicate is not always false",
    )
    # Both Rust forwarding layers reborrow the caller's arena, context, budget
    # and retention predicate. The public function supplies its own predicate.
    for caller, callee, n in (
        ("convertible", "convertible_retaining::<", 6),
        ("convertible_retaining", "convert_retaining::<", 7),
        ("convert_retaining", "convert(", 7),
    ):
        g = Graph(function(mir, caller))
        line = only(
            (l for p in g.normal for l in g.blocks[p] if l.startswith("_0 = ")),
            "public forwarder",
        )
        require(line.startswith("_0 = " + callee), "changed public forwarder")
        values = [
            g.origin(a)
            for a in re.findall(r"(?:move|copy) (_\d+)", line.rsplit(" -> [", 1)[0])
        ]
        require(
            values[:6] == [f"_{i}" for i in range(1, 7)] and len(values) == 7,
            "public comparison changed its arguments",
        )
        if n == 6:
            require(
                values[6] == "const conversion::convertible::promoted[0]",
                "changed ordinary retention",
            )
        elif caller == "convert_retaining":
            cast = only(
                re.findall(r"^(_\d+) as &dyn std::ops::Fn", values[6]),
                "borrowed retention",
            )
            require(g.origin(cast) == "_7", "changed retention")
        else:
            require(values[6] == "_7", "changed comparison retention")
    g = Graph(function(mir, "convert"))
    run = only(
        (l for p in g.normal for l in g.blocks[p] if " = drive(" in l),
        "public comparison entry",
    )
    a, ctx, op, b = inputs(run)
    require(
        [g.origin(x) for x in (a, ctx, b)] == ["_1", "_2", "_6"], "changed public state"
    )
    (q,) = call(g, op, "Operation::<'_>::CheckConversion")
    terms, shared, ret = inputs(g.origin(q))
    require(
        g.origin(q)
        == f"Query::<'_> {{ terms: move {terms}, shared_type: move {shared}, retained: move {ret} }}"
        and re.fullmatch(
            r"comparison::Terms \{ left: move _\d+, right: move _\d+ \}",
            g.origin(terms),
        )
        and g.origin(shared) == "_5"
        and [g.origin(k) for k in inputs(g.origin(terms))] == ["_3", "_4"],
        "public comparison built a different query",
    )
    ref = only(
        re.findall(r"^(_\d+) as &dyn std::ops::Fn", g.origin(ret)), "query's predicate"
    )
    require(g.origin(ref) == "_7", "public query lost its retention")
    mapped = only(
        (l for p in g.normal for l in g.blocks[p] if l.startswith("_0 = ")),
        "public result",
    )
    require(
        re.fullmatch(
            r"_0 = Result::<JudgmentValue, CoreError>::map::<bool, fn\(JudgmentValue\) -> bool \{JudgmentValue::require_converted\}>\(move "
            + run.split()[0]
            + r", JudgmentValue::require_converted\) -> \[.*\];",
            mapped,
        ),
        "public comparison ignored its result",
    )


def selectors(s, mir):
    public(mir)
    g = s.g

    def frame(arm, slot, ty):
        return f"(({g.origin(s.frame)} as {arm}).{slot}: {ty})"

    def field(expr, query):
        value = g.origin(expr)
        q = re.fullmatch(r"\((_\d+)\.1: " + re.escape(HANDLE) + r"\)", value)
        if q and g.origin(q[1]) == query:
            return "carrier"
        q = re.fullmatch(
            r"\(\((_\d+)\.0: typing::judgments::comparison::Terms\)\.(0|1): "
            + re.escape(HANDLE)
            + r"\)",
            value,
        )
        require(
            q and g.origin(q[1]) == query,
            "checked a field from another query: " + value,
        )
        return ("left", "right")[int(q[2])]

    def qframe(arm):
        return frame(arm, 0, "typing::judgments::comparison::Query<'_>")

    entry = only(s.dispatch("CheckConversion"), "public inference")
    require(
        entry[0] == ("push", "ConversionType", ("CheckConversion.0",))
        and entry[1][:2] == ("run", "Infer")
        and entry[2:] == (("dispatch",),),
        "public carrier was not inferred",
    )
    initial = field(
        entry[1][2][0],
        f"(({s.current} as CheckConversion).0: typing::judgments::comparison::Query<'_>)",
    )
    arm = only(s.resume("ConversionType"), "checked formation")
    next_frame = inputs(constructor(s, ">::ConversionLeft"))
    q, sortCopy, saved = next_frame
    require(
        g.origin(q) == qframe("ConversionType"), "formation dropped the original query"
    )
    ar, sig, original, budget = call(g, success(g, saved), "weak_head_normalize")
    (ctx,) = call(g, sig, "typing::Context::signature")
    (returned,) = call(g, original, "JudgmentValue::require_inferred")
    require(
        [g.origin(x) for x in (ar, ctx, returned, budget)]
        == ["_1", g.origin(s.context), s.value, g.binding("budget")],
        "formation did not normalize the inferred handle on the original signature and budget",
    )
    (inspected,) = call(g, sortCopy, "<Sort as Clone>::clone")
    ar, ctx, carrier, sortInput, budget = call(
        g, success(g, inspected), "inferred_sort"
    )
    require(
        [g.origin(x) for x in (ar, ctx, budget)]
        == ["_1", g.origin(s.context), g.binding("budget")]
        and g.origin(sortInput) == g.origin(saved),
        "formation inspected another type or state",
    )
    sortCarrier = field(carrier, qframe("ConversionType"))
    require(
        sortCarrier == "carrier" and arm[1][:2] == ("push", "ConversionLeft"),
        "formation lost its carrier or left-check return",
    )

    def checked(path, name, expectedSort):
        req, push, op, dispatch = path
        require(
            req == ("require", "inferred" if name == "ConversionType" else "checked")
            and push[0] == "push"
            and op[:2] == ("run", "CheckFormed")
            and dispatch == ("dispatch",),
            "public operand skipped its formation or predecessor",
        )
        h, P, tag = op[2]
        require(
            tag.startswith("Option::<Sort>::Some(")
            and g.origin(only(inputs(tag), "formed sort")) == expectedSort,
            "operand was checked at a different sort",
        )
        return field(h, qframe(name)), field(P, qframe(name))

    left, leftP = checked(arm, "ConversionType", g.origin(inspected))
    rightArm = only(s.resume("ConversionLeft"), "right operand")
    right, rightP = checked(
        rightArm, "ConversionLeft", frame("ConversionLeft", 1, "term::Sort")
    )
    require(
        rightArm[1]
        == ("push", "ConversionRight", ("ConversionLeft.0", "ConversionLeft.2")),
        "lost saved sort between checks",
    )
    finalArm = only(s.resume("ConversionRight"), "checked result")
    req, save, prefix, push, deliver, pop = finalArm
    require(
        req == ("require", "checked")
        and save[0] == "save"
        and prefix == ("push", "ConversionScope", (save[1],))
        and push
        == ("push", "Conversion", ("comparison::Work::SharedSort(ConversionRight.0)",))
        and (deliver, pop) == (("deliver", "Inferred"), ("pop",)),
        "did not resume the checked query",
    )
    require(
        only(s.resume("ConversionScope"), "return from comparison")
        == (
            ("require", "converted"),
            ("truncate", "ConversionScope.0"),
            ("deliver", "Converted"),
            ("pop",),
        ),
        "checked comparison did not restore its original context",
    )
    _, origin = delivery(s, s.arm(s.frame_switch, "Pending", "ConversionRight"))
    result = g.origin(origin)
    handed = (
        "saved"
        if result == frame("ConversionRight", 1, HANDLE)
        else field(result, qframe("ConversionRight"))
    )
    return {
        "initial": initial,
        "sortCarrier": sortCarrier,
        "left": left,
        "leftP": leftP,
        "right": right,
        "rightP": rightP,
        "handed": handed,
    }


def render(fields):
    source = (
        Path(__file__).with_name("StrictProgram.lean.in").read_text(encoding="utf8")
    )
    for key, value in fields.items():
        require("@@" + key + "@@" in source, "missing extraction field " + key)
        source = source.replace("@@" + key + "@@", value)
    return source


def controls(s, body, typing, term):
    # Select the actual right operand and resumption value in the driver.
    path = only(s.resume("ConversionLeft"), "right operand")
    right = path[2][2][0]
    before = "copy " + right + ";"
    require(body.count(before) == 1, "ambiguous right-operand control")
    yield (
        "LeftCheckedTwice",
        Schedule(
            Graph(body.replace(before, before.replace(").1:", ").0:"))), typing, term
        ),
    )
    start = s.arm(s.frame_switch, "Pending", "ConversionRight")
    pc, result = delivery(s, start)
    line = only(
        (line for line in s.g.blocks[pc] if line.startswith(result + " = copy ")),
        "saved result",
    )
    query = only(
        (l.split()[0] for l in s.g.blocks[start] if " as ConversionRight).0:" in l),
        "right query",
    )
    require(body.count(line) == 1, "ambiguous final saved key")
    yield (
        "CarrierAsInferredType",
        Schedule(
            Graph(body.replace(line, f"{result} = copy ({query}.1: {HANDLE});")),
            typing,
            term,
        ),
    )


def check(lean, out, s, mir, body, typing, term, run_lean):
    fields = selectors(s, mir)
    run_lean(lean, out, "StrictProgram", render(fields))
    protocol = (
        Path(__file__).with_name("StrictProtocol.lean").read_text(encoding="utf8")
    )
    log = run_lean(lean, out, "StrictProtocol", protocol)
    for name in ("recorded", "public_strict"):
        require(
            f"'Omega.DriverFlow.StrictProgram.{name}' depends on axioms: [propext, Quot.sound]"
            in log.splitlines(),
            "unexpected protocol axioms",
        )
    # infer_sort calls inferred_sort on every successful inference. Its extracted
    # routes require normalization of the inferred operand and inspection of its
    # returned Sort payload on precisely the successful sort branch.
    sort_program = sort_calls.module(mir, term)
    require(
        "| true, true, true => ([.infer, .normalize, .inspect], .returned)"
        in sort_program,
        "inferred_sort changed",
    )
    control = """
open Omega.DriverFlow.StrictProgram
private def phases : Phases Unit Nat Nat where
  infer _ h := if h == 2 then some (3,()) else none
  normalize _ h := ((), if h == 3 || h == 4 then some 4 else none)
  inspect _ h := if h == 4 then some (true,0) else none
  check _ h P _ := if h == 0 && P == 2 then some () else none
example : strictRun phases () 0 1 2 = none := by decide
example : strictRun phases () 0 0 2 = some (0,()) := by decide
"""
    run_lean(lean, out, "StrictChecks", "import StrictProgram\n" + control)
    for label, changed in controls(s, body, typing, term):
        target = label + "Program"
        run_lean(
            lean,
            out,
            target,
            render(selectors(changed, mir)).replace(
                "namespace Omega.",
                "set_option linter.unusedVariables false\nnamespace Omega.",
                1,
            ),
        )
        run_lean(lean, out, label, "import " + target + "\n" + control, "decide")
    return fields
