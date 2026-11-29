"""Read the child result operands of the ordinary Pi and lambda continuations."""

import re
from copy import copy

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.driver_flow.schedule import Schedule
from soundness.ground.product_frames import exact
from soundness.typing.compiled_leaf import arguments, call, function, returns
from soundness.typing.compiled_sort_head import sort_head


def places(expr):
    return re.findall(r"(?:copy|move) (_\d+)", expr)


def sort_from_check(g, expr):
    """Which inferred_sort call provided this successful returned sort?"""
    value = re.fullmatch(r"\(\((_\d+) as Continue\)\.0: term::Sort\)", g.origin(expr))
    require(value, "expected the successful inferred sort")
    branch = g.origin(value[1])
    require("as Try>::branch(" in branch, "sort bypassed its Result")
    return g.origin(only(places(branch), "sort check result"))


def compiled_results(s, typing, term):
    # The scheduler has already checked both child requests and binder saves,
    # pushes and restores. Add the values produced at those same program points.
    s = copy(s)
    g = s.g
    s.events = {pc: () for pc in g.normal}

    def record(pc, *event):
        s.events[pc] += (event,)

    def operand(expr):
        return "child result" if g.origin(expr) == s.inferred else s.field(expr)

    checks = {}
    for pc in g.normal:
        for line in g.blocks[pc]:
            if " = inferred_sort(" in line:
                result, rhs = line.split(" = ", 1)
                a, ctx, query, ty, budget = places(rhs)
                field = operand(query)
                if field in (
                    "FormationDomain.1",
                    "FormationCodomain.1",
                    "LambdaDomain.0",
                ):
                    require(
                        g.origin(a) == "_1"
                        and g.origin(budget) == "_4"
                        and g.origin(ctx).startswith(
                            "<typing::Context as Clone>::clone("
                        ),
                        "sort read changed the inference context",
                    )
                    checks[field] = g.origin(result)
                    record(pc, "sort", field, operand(ty))
            elif " = judgments::Pending::<'_>::FormationCodomain {" in line:
                domain_sort = places(line)[2]
                record(pc, "save domain sort", sort_from_check(g, domain_sort))
            elif " = levels::<impl term::Level>::maximum(" in line:
                left, right = [g.origin(x) for x in places(line)]
                require(
                    left.startswith("Sort::level(")
                    and right.startswith("Sort::level("),
                    "product did not join the sort levels",
                )
                record(
                    pc,
                    "max",
                    operand(places(left)[0]),
                    sort_from_check(g, places(right)[0]),
                )
            elif m := re.fullmatch(
                r"(_\d+) = Sort::(Type|Strict)\(move (_\d+)\);", line
            ):
                if g.origin(m[3]).startswith("levels::<impl term::Level>::maximum("):
                    record(pc, "form sort", m[1], m[2])
            elif m := re.fullmatch(
                r"(_\d+) = term::TermArena::insert\(move (_\d+), move (_\d+)\) -> .*;",
                line,
            ):
                if g.origin(m[2]) != "_1":
                    continue
                row = g.origin(m[3])
                if row.startswith("Term::Pi {"):
                    require(
                        re.fullmatch(
                            r"Term::Pi \{ domain: move _\d+, codomain: move _\d+ \}",
                            row,
                        ),
                        "unknown Pi allocation",
                    )
                    record(pc, "insert pi", m[1], *(operand(x) for x in places(row)))
                elif row.startswith("Term::Sort("):
                    record(
                        pc,
                        "insert sort",
                        m[1],
                        g.origin(only(places(row), "inserted sort")),
                    )
            elif m := re.fullmatch(rf"{s.inferred} = (?:copy|move) (_\d+);", line):
                record(pc, "set result", m[1])
            elif m := re.search(
                r"JudgmentValue::Inferred\((?:copy|move) (_\d+)\);", line
            ):
                record(pc, "deliver", operand(m[1]))

    for frame, field in (
        ("FormationDomain", "FormationDomain.1"),
        ("LambdaDomain", "LambdaDomain.0"),
    ):
        expected = (("sort", field, "child result"),)
        if frame == "FormationDomain":
            expected += (("save domain sort", checks[field]),)
        require(
            s.resume(frame) == {expected + (("dispatch",),)},
            f"{frame} lost its inferred annotation",
        )

    lam = only(s.resume("LambdaBody"), "lambda result route")
    require(
        len(lam) == 4
        and lam[0][0] == "insert pi"
        and lam[0][2:] == ("LambdaBody.0", "child result")
        and lam[1:]
        == (("set result", lam[0][1]), ("deliver", "child result"), ("pop",)),
        "lambda did not return the saved domain and the inferred body type",
    )

    exact(typing, "enum Formation {Pi, Sigma,}")
    exact(term, "pub enum Sort {Type(Level), Strict(Level),}")
    tests = {}
    for pc in g.normal:
        if m := re.search(r"discriminant\((_\d+)\);", " ".join(g.blocks[pc])):
            if s.field(m[1]) == "FormationCodomain.0":
                tests["formation"] = pc
            elif (
                g.origin(m[1]).endswith("as Continue).0: term::Sort)")
                and sort_from_check(g, m[1]) == checks["FormationCodomain.1"]
            ):
                tests["codomain"] = pc
    for tag, sort in enumerate(("Type", "Strict")):
        routes = {
            pc: s.arm(pc, "Pending", "FormationCodomain")
            for pc in (s.inner_switch, s.frame_switch)
        }
        routes[tests["formation"]] = g.edges[tests["formation"]]["0"]
        routes[tests["codomain"]] = g.edges[tests["codomain"]][str(tag)]
        pi = only(s.segments(s.frame_switch, routes), "Pi result route")
        require(
            len(pi) == 7
            and pi[:2]
            == (
                ("sort", "FormationCodomain.1", "child result"),
                ("max", "FormationCodomain.2", checks["FormationCodomain.1"]),
            )
            and pi[2][0] == "form sort"
            and pi[2][2] == sort
            and pi[3][0] == "insert sort"
            and pi[3][2] == pi[2][1]
            and pi[4:]
            == (("set result", pi[3][1]), ("deliver", "child result"), ("pop",)),
            "Pi did not deliver the allocated codomain-modality maximum",
        )

    return s, tests


def check(mir, typing, term, schedule):
    compiled_results(schedule, typing, term)
    exact(term, "pub enum Level { Constant(u32),")
    get_level = Graph(function(mir, r"term::<impl [^\n]+>::level"))
    clone = call(get_level, r"<term::Level as Clone>::clone")
    (place,) = arguments(get_level, clone)
    require(
        clone[1] == "_0"
        and get_level.defs[place]
        == {f"&(((*_1) as {tag}).0: term::Level)" for tag in ("Type", "Strict")},
        "Sort::level cloned another field",
    )
    maximum = Graph(function(mir, r"levels::<impl [^\n]+>::maximum"))
    max_call = call(maximum, r"<u32 as Ord>::max")
    left, right = arguments(maximum, max_call)
    left_field = re.fullmatch(
        r"\(\(\((_\d+)\.0: term::Level\) as Constant\)\.0: u32\)", left
    )
    require(
        left_field
        and right == left.replace(".0: term::Level", ".1: term::Level")
        and tuple(maximum.origin(x) for x in places(maximum.origin(left_field[1])))
        == ("_1", "_2"),
        "literal maximum used another input level",
    )
    returns(maximum, rf"_0 = term::Level::Constant\(move {max_call[1]}\);")
    product = left_field[1]
    pc = 0
    for field in (0, 1):
        require(
            any(
                f" = discriminant(({product}.{field}: term::Level));" in line
                for line in maximum.blocks[pc]
            ),
            "literal maximum tested a different level",
        )
        pc = maximum.edges[pc]["0"]
    require(
        max_call[0] in maximum.blocks[pc]
        and f"_0 = term::Level::Constant(move {max_call[1]});"
        in maximum.blocks[maximum.edges[pc]["return"]],
        "literal maximum bypassed its checked result",
    )
    head = sort_head(mir, schedule.variants["Term"].index("Sort"))

    body = driver_body(mir)
    old = only(
        (
            line
            for pc in schedule.g.normal
            for line in schedule.g.blocks[pc]
            if " = Term::Pi {" in line
            and schedule.field(places(line)[0]) == "LambdaBody.0"
        ),
        "lambda result row",
    )
    dom, cod = places(old)
    swapped = old.replace("codomain: move " + cod, "codomain: move " + dom)
    require(swapped != old, "missing result operand")
    try:
        compiled_results(
            Schedule(Graph(body.replace(old, swapped)), typing, term), typing, term
        )
    except ValueError as error:
        require(
            "lambda did not return" in str(error), "wrong compiled mutation failure"
        )
    else:
        raise ValueError("lambda delivered its domain as the body type")
    read_sort = only(
        (line for pc in schedule.g.normal for line in schedule.g.blocks[pc]
         if " = inferred_sort(" in line
         and schedule.field(places(line.split(" = ", 1)[1])[2]) == "FormationCodomain.1"),
        "codomain sort callback",
    )
    query, inferred = places(read_sort.split(" = ", 1)[1])[2:4]
    # Hand the callback the original codomain in place of its synthesized type.
    wrong = re.sub(rf"(?:move|copy) {inferred}\b", f"copy {query}", read_sort)
    require(read_sort != wrong, "missing inferred codomain operand")
    try:
        compiled_results(Schedule(Graph(body.replace(read_sort, wrong)), typing, term), typing, term)
    except ValueError as error:
        require("Pi did not deliver" in str(error), "wrong codomain callback mutation failure")
    else:
        raise ValueError("Pi normalized the codomain term in place of its inferred type")
    return {
        "normalized_literal_sort": head,
        "returns": ["Pi", "Lambda"],
        "control": "repeat lambda domain",
        "sort_control": "normalize codomain term instead of its inferred type",
    }
