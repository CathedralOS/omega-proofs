"""Extract the root synthesis check, its submitted query and the accepted Boolean from MIR."""

import re
from pathlib import Path

from soundness.driver_flow.application_values import call, constructor, success
from soundness.driver_flow.comparison_callbacks import bodies
from soundness.driver_flow.envelope import require
from soundness.driver_flow.handle_values import HANDLE, inputs, method
from soundness.driver_flow.mir import Graph, driver_body, only

HERE = Path(__file__).resolve().parent


def query_fields(mir):
    body = only(
        re.findall(
            r"^fn (comparison::<impl at [^\n]+>::ordinary\([^\n]+\{.*?^\})$",
            mir,
            re.MULTILINE | re.DOTALL,
        ),
        "ordinary comparison query",
    )
    g = Graph(body)
    require(
        len(g.blocks) == 1 and g.blocks[0][-1] == "return;",
        "query constructor changed control flow",
    )
    output = re.fullmatch(
        r"Query::<'_> \{ terms: move (_\d+), shared_type: move (_\d+), retained: move (_\d+) \}",
        g.origin("_0"),
    )
    require(output, "query field layout")
    pair, carrier, retention = output.groups()
    terms = re.fullmatch(
        r"comparison::Terms \{ left: move (_\d+), right: move (_\d+) \}", g.origin(pair)
    )
    require(terms, "comparison term layout")
    coercion = only(
        (
            line.split(" = ", 1)[1].removesuffix(";")
            for line in g.blocks[0]
            if line.startswith(retention + " = ")
        ),
        "retention coercion",
    )
    ref = re.fullmatch(
        r"move (_\d+) as &dyn std::ops::Fn\(u32\) -> bool \(PointerCoercion\(Unsize, Implicit\)\)",
        coercion,
    )
    require(
        ref
        and re.fullmatch(
            r"const typing::judgments::comparison::Query::<'_>::ordinary::promoted\[0\]",
            g.origin(ref[1]),
        ),
        "ordinary query changed retention",
    )
    promoted = only(
        re.findall(
            r"^const (comparison::<impl at [^\n]+>::ordinary::promoted\[0\]: [^\n]+\{.*?^\})",
            mir,
            re.MULTILINE | re.DOTALL,
        ),
        "ordinary retention",
    )
    require(
        Graph(promoted).origin("_0") == "expand_all",
        "ordinary query did not expand definitions",
    )
    formals = {"_1": "actual", "_2": "expected", "_3": "carrier"}
    return [formals[g.origin(x)] for x in (*terms.groups(), carrier)], body


def structural_success(mir):
    g = Graph(bodies(mir)["resume"])
    calls = []
    for pc in g.normal:
        site = g.blocks[pc][-1]
        if "::structurally_equal_dag(" not in site:
            continue
        arena, left, right = inputs(site)
        pair = re.fullmatch(
            r"\(\((_[0-9]+)\.0: typing::judgments::comparison::Terms\)\.0: "
            + re.escape(HANDLE)
            + r"\)",
            g.origin(left),
        )
        if (
            pair
            and g.origin(pair[1])
            == "((_1 as SharedSort).0: typing::judgments::comparison::Query<'_>)"
        ):
            require(
                g.origin(arena) == "_2"
                and g.origin(right) == g.origin(left).replace(").0: ", ").1: "),
                "structural comparison read a different pair",
            )
            calls.append(pc)
    site = only(calls, "structural comparison of the original terms")
    cond = g.edges[site]["return"]
    result = g.blocks[site][-1].split(" = ", 1)[0]
    require(
        g.blocks[cond][-1].startswith(f"switchInt(move {result})"),
        "structural result was ignored",
    )
    pc = g.edges[cond]["otherwise"]
    statements = []
    seen = set()
    while pc not in seen:
        seen.add(pc)
        for line in g.blocks[pc]:
            if not line.startswith(("Storage", "goto ", "drop(")):
                statements.append(line)
        if g.blocks[pc][-1] == "return;":
            break
        pc = only(g.targets(pc), "structural success successor")
    complete, ret, exit_line = statements
    require(
        complete.endswith(" = comparison::Step::<'_>::Complete(const true);")
        and ret
        == f"_0 = Result::<comparison::Step<'_>, CoreError>::Ok(move {complete.split()[0]});"
        and exit_line == "return;",
        "structural match did not return its own success",
    )


def forwarded_boolean(s):
    g = s.g

    def delivered(pc):
        if pc in (s.outer, s.pop):
            return "continued"
        if g.result_class(pc) == "error":
            return "error"
        for line in g.blocks[pc]:
            if line.startswith(s.value + " = "):
                return g.origin(line.removesuffix(";").split(" = ", 1)[1])
        return None

    def payload(expr):
        require(
            expr.startswith("JudgmentValue::Converted("), "wrong conversion return kind"
        )
        return only(inputs(expr), "returned Boolean")

    returning = g.walk(s.arm(s.frame_switch, "Pending", "ConversionScope"), delivered)
    forwarded = payload(only(returning, "scope-exit value"))
    consumed = only(
        call(g, forwarded, "JudgmentValue::require_converted"),
        "comparison before scope restore",
    )
    require(g.origin(consumed) == s.value, "scope exit replaced the comparison result")
    returning = g.walk(s.arm(s.frame_switch, "Pending", "Conversion"), delivered)
    done = payload(only(returning - {"continued", "error"}, "callback completion"))
    source = re.fullmatch(r"\(\((_[0-9]+) as Complete\)\.0: bool\)", g.origin(done))
    require(source, "callback completion ignored its returned Boolean")
    work, arena, ctx, value, budget = call(
        g, success(g, source[1]), "comparison::Work::<'_>::resume"
    )
    expected = f"(({g.origin(s.frame)} as Conversion).0: typing::judgments::comparison::Work<'_>)"
    require(
        [g.origin(x) for x in (work, arena, ctx, value, budget)]
        == [expected, "_1", g.origin(s.context), s.value, g.binding("budget")],
        "comparison ran with another query, context or budget",
    )


def root_protocol(s, mir):
    from soundness.driver_flow import reflexive_conversion

    g = s.g
    formation = only(s.resume("CheckExpected"), "goal formation")
    require(
        [x[0] for x in formation] == ["require", "run", "dispatch"]
        and formation[0][1] == "inferred"
        and formation[1][:2] == ("run", "CheckFormed")
        and formation[1][2][:2] == ("CheckExpected.0", "CheckExpected.1"),
        "goal formation lost the request",
    )
    some = only(inputs(formation[1][2][2]), "formed goal sort")
    require(formation[1][2][2].startswith("Option::<Sort>::Some("), "goal sort absent")
    arena, ctx, goal, actual, budget = call(g, success(g, some), "inferred_sort")
    require(
        g.origin(arena) == "_1"
        and g.origin(ctx) == g.origin(s.context)
        and g.origin(goal) == f"(({s.frame} as CheckExpected).1: {HANDLE})"
        and g.origin(actual) == s.inferred
        and g.origin(budget) == g.binding("budget"),
        "goal formation used another operand or context",
    )
    infer = only(
        (
            p
            for p in s.dispatch("CheckFormed")
            if any(e[:2] == ("push", "CheckActual") for e in p)
        ),
        "ordinary checking arm",
    )
    require(
        [x[0] for x in infer] == ["save", "push", "push", "run", "dispatch"]
        and infer[1] == ("push", "CheckScope", (infer[0][1],))
        and infer[3] == ("run", "Infer", ("CheckFormed.0",))
        and infer[2][2][0] == "CheckFormed.1",
        "ordinary check lost its witness, goal or saved context",
    )
    _, shared = inputs(constructor(s, ">::CheckActual"))
    arena, row = call(g, shared, "term::TermArena::insert")
    sort = only(call(g, row, "Term::Sort"), "carrier sort")
    some = re.fullmatch(r"\(\((_[0-9]+) as Some\)\.0: term::Sort\)", g.origin(sort))
    require(
        g.origin(arena) == "_1"
        and some
        and g.origin(some[1])
        == f"(({s.current} as CheckFormed).2: std::option::Option<term::Sort>)",
        "wrong sort inserted for root comparison",
    )

    # The existing handoffs gate checks the three caller-side arguments of
    # Query::ordinary. Follow that value into Work::SharedSort in Convert.
    paths = s.dispatch("Convert")
    direct = (("deliver", "Converted"), ("pop",))
    require((direct in paths) == (reflexive_conversion.arm_source(s.typing) == "reflexive"),
            "compiled Convert routes disagree with the source dispatcher")
    if direct in paths:
        require(reflexive_conversion.project(driver_body(mir), s.typing) == ("left", "right", "true"),
                "unrecognized direct comparison return")
        paths = paths - {direct}
    dispatch = only(paths, "conversion through shared-sort inference")
    require(
        [e[0] for e in dispatch] == ["save", "push", "push", "run", "dispatch"]
        and dispatch[1] == ("push", "ConversionScope", (dispatch[0][1],))
        and dispatch[2]
        == ("push", "Conversion", ("comparison::Work::SharedSort(Convert.0)",))
        and dispatch[3][:2] == ("run", "Infer"),
        "conversion received a different query",
    )
    field = re.fullmatch(
        r"\((_[0-9]+)\.1: " + re.escape(HANDLE) + r"\)", dispatch[3][2][0]
    )
    require(
        field
        and g.origin(field[1])
        == f"(({s.current} as Convert).0: typing::judgments::comparison::Query<'_>)",
        "conversion inferred another carrier",
    )
    restored = only(s.resume("CheckScope"), "checking scope restoration")
    require(
        restored
        == (
            ("require", "checked"),
            ("truncate", "CheckScope.0"),
            ("deliver", "Checked"),
            ("pop",),
        ),
        "checking did not restore saved context",
    )

    extract = Graph(method(mir, "require_converted", "(_1: JudgmentValue) -> bool"))
    require(
        extract.origin("_0") == "((_1 as Converted).0: bool)",
        "Boolean extractor substituted another value",
    )
    disc = extract.blocks[0][-2].split()[0]
    require(
        extract.origin(disc) == "discriminant(_1)"
        and extract.blocks[0][-1].startswith(f"switchInt(move {disc})"),
        "Boolean extractor ignored judgment tag",
    )
    tag = str(s.variants["JudgmentValue"].index("Converted"))
    for arm, dst in extract.edges[0].items():
        require(
            extract.walk(
                dst, lambda pc: True if extract.blocks[pc][-1] == "return;" else None
            )
            == ({True} if arm == tag else set()),
            "Boolean extractor accepts another judgment",
        )
    switch = s.arm(s.compared_switch, "Compared", "Check")
    cond = re.match(r"switchInt\(move (_\d+)\)", g.blocks[switch][-1])
    require(
        cond and set(g.edges[switch]) == {"0", "otherwise"},
        "missing check comparison guard",
    )
    value = only(
        call(g, cond[1], "JudgmentValue::require_converted"),
        "checked conversion result",
    )
    require(g.origin(value) == s.value, "check branches on a different conversion")
    accepts = []
    for arm in ("otherwise", "0"):
        paths = s.segments(g.edges[switch][arm], {})
        require(
            paths in (set(), {(("deliver", "Checked"), ("pop",))}),
            "unexpected return from check comparison",
        )
        accepts.append(str(bool(paths)).lower())
    fields, body = query_fields(mir)
    return fields + accepts, body, switch


def source(values):
    text = (HERE / "RootCheck.lean.in").read_text(encoding="utf8")
    for key, value in zip(
        ("LEFT", "RIGHT", "CARRIER", "TRUE", "FALSE"), values, strict=True
    ):
        text = text.replace("@" + key + "@", value)
    return text


def check_root(lean, out, s, body_mir, typing, term, mir, run_lean, change_block):
    from soundness.driver_flow.schedule import Schedule

    structural_success(mir)
    forwarded_boolean(s)
    values, body, guard = root_protocol(s, mir)
    log = run_lean(lean, out, "RootCheck", source(values))
    for name in (
        "split_call",
        "successful",
        "raw_root_inference",
        "compiled_root_run",
        "cached_success",
    ):
        require(
            f"'Omega.DriverFlow.RootCheck.{name}' depends on axioms: [propext, Quot.sound]"
            in log.splitlines(),
            "unexpected root check axioms",
        )
    bad = re.sub(
        r"(comparison::Terms \{ left: move )(_\d+)(, right: move )(_\d+)",
        r"\g<1>\4\3\2",
        body,
    )
    require(bad != body, "query mutation unchanged")
    wrong, _, _ = root_protocol(s, mir.replace(body, bad, 1))
    run_lean(lean, out, "SwapSubmittedTypes", source(wrong), "Type mismatch")
    branch = s.g.edges[guard]
    original = f"0: bb{branch['0']}, otherwise: bb{branch['otherwise']}"
    swapped = f"0: bb{branch['otherwise']}, otherwise: bb{branch['0']}"
    mutated = change_block(
        body_mir, s, guard, lambda block: block.replace(original, swapped)
    )
    changed, _, _ = root_protocol(Schedule(Graph(mutated), typing, term), mir)
    run_lean(lean, out, "AcceptFailedCheck", source(changed), "decide")
    return dict(
        zip(
            ("left", "right", "carrier", "true_returns", "false_returns"),
            values,
            strict=True,
        )
    )
