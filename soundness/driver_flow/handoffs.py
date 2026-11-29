"""Check operand-sensitive transfers for the ordinary dependent function rules."""

import re

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import only


def check_observed_terms(s):
    g = s.g

    def ops(expr):
        return re.findall(r"(?:move|copy) (_\d+)", expr)

    def row_input(place):
        call = g.origin(place)
        require(
            call.startswith("term::TermArena::get("), "dispatch used another term table"
        )
        arena, term = ops(call)
        require(g.origin(arena) == "_1", "dispatch used another arena")
        return g.origin(term)

    inspected = re.search(r"discriminant\((_[0-9]+)\)", g.blocks[s.term_switch][-2])[1]
    expected = f"(({s.current} as Infer).0: arena::Handle<term::Term>)"
    require(
        row_input(inspected) == expected, "inference inspected a different source term"
    )
    construction = only(
        (
            line
            for pc in g.normal
            for line in g.blocks[pc]
            if ">::CheckLambdaDomain {" in line
        ),
        "lambda annotation frame construction",
    )
    children = ops(construction)
    expected_term = f"(({s.current} as CheckFormed).0: arena::Handle<term::Term>)"
    expected_type = expected_term.replace(").0:", ").1:")
    for variable, tag in zip(children, ["Lambda", "Lambda", "Pi", "Pi"], strict=True):
        projection = re.fullmatch(
            rf"\(\((_[0-9]+) as {tag}\)\.\d+: .*\)", g.origin(variable)
        )
        require(
            projection is not None, "lambda frame got children from another constructor"
        )
        term = row_input(projection[1])
        if tag == "Lambda":
            require(term == expected_term, "direct check inspected a different witness")
            continue
        success = re.fullmatch(r"\(\((_[0-9]+) as Continue\)\.0: .*\)", term)
        require(success is not None, "expected Pi was not returned by normalization")
        branch = g.origin(success[1])
        require(
            " as Try>::branch(" in branch,
            "expected Pi did not inspect the successful result",
        )
        norm = g.origin(only(ops(branch), "result tested for normalization"))
        require(
            norm.startswith("weak_head_normalize(")
            and g.origin(ops(norm)[2]) == expected_type,
            "lambda was checked against a different normalized goal",
        )
    branch = g.find("::structurally_equal(")
    written, expected = ops(g.blocks[branch][-1])[1:]
    require(
        [s.field(written), s.field(expected)]
        == ["CheckLambdaDomain.0", "CheckLambdaDomain.2"],
        "lambda bypass compared different annotations",
    )


def handoffs(s):
    check_observed_terms(s)
    for tag, frame, first, second, metadata in (
        ("Pi", "FormationDomain", "Pi.0", "Pi.1", ("Formation::Pi",)),
        ("Lambda", "LambdaDomain", "Lambda.0", "Lambda.1", ()),
        ("Apply", "ApplyFunction", "Apply.0", "Apply.1", ()),
    ):
        expected = (
            ("push", frame, metadata + (first, second)),
            ("run", "Infer", (first,)),
            ("dispatch",),
        )
        require(
            s.dispatch("Infer", tag) == {expected},
            f"{tag} inference scheduled different children",
        )
    require(
        s.dispatch("Check")
        == {
            (
                ("push", "CheckExpected", ("Check.0", "Check.1")),
                ("run", "Infer", ("Check.1",)),
                ("dispatch",),
            )
        },
        "check skipped the expected type",
    )
    for frame, domain, child, saved, index in (
        ("FormationDomain", 1, 2, "FormationCodomain", 2),
        ("LambdaDomain", 0, 1, "LambdaBody", 0),
    ):
        for trace in s.resume(frame):
            require(
                [e[0] for e in trace]
                == ["require", "save", "bind", "push", "run", "dispatch"]
                and trace[2][1] == f"{frame}.{domain}"
                and trace[3][1] == saved
                and trace[3][2][-1] == trace[1][1]
                and trace[3][2][0] == f"{frame}.0"
                and trace[4] == ("run", "Infer", (f"{frame}.{child}",)),
                f"{frame} corrupts the binder or its child",
            )
            if frame == "FormationDomain":
                require(
                    trace[3][2][1] == f"{frame}.{index}", "formation lost its codomain"
                )
    checked = s.resume("Compared", "Annotation")
    require(
        checked
        == {
            (
                ("require", "converted"),
                ("bind", "Annotation.0"),
                ("run", "Check", ("Annotation.1", "Annotation.3")),
                ("dispatch",),
            )
        },
        "lambda annotation lost its binder, body or codomain",
    )
    forms = s.dispatch("CheckFormed")
    direct = [
        p for p in forms if any(e[:2] == ("push", "CheckLambdaDomain") for e in p)
    ]
    require(
        len(direct) == 1
        and direct[0][-3:]
        == (
            ("push", "CheckLambdaDomain", ("Lambda.0", "Lambda.1", "Pi.0", "Pi.1")),
            ("run", "Infer", ("Pi.0",)),
            ("dispatch",),
        ),
        "formed lambda lost its expected Pi domain",
    )
    for frame, a, b in (
        ("ApplyPair", "ApplyPair.1", "ApplyPair.0"),
        ("Compared.Argument", "Argument.1", "Argument.2"),
    ):
        name, _, sub = frame.partition(".")
        for trace in s.resume(name, sub or None):
            require(
                ("returns_substitution", a, b) in trace,
                "wrong substitution result at " + frame,
            )
    actual = s.inferred
    require(
        s.resume("CheckActual")
        == {
            (
                ("require", "inferred"),
                ("push", "Compared", (f"Compared::Check(CheckActual.0,{actual})",)),
                (
                    "run",
                    "Convert",
                    (f"Query::ordinary({actual},CheckActual.0,CheckActual.1)",),
                ),
                ("dispatch",),
            )
        },
        "ordinary check compares a different inferred or expected type",
    )
    for path in s.resume("CheckLambdaAnnotation"):
        require(
            path[-2]
            == (
                "run",
                "Convert",
                (
                    "Query::ordinary(CheckLambdaAnnotation.0,CheckLambdaAnnotation.2,CheckLambdaAnnotation.4)",
                ),
            ),
            "annotation continuation compares different domains",
        )
    fast = s.g.find("::structurally_equal(")
    switch = s.g.edges[fast]["return"]
    result = s.g.blocks[fast][-1].split(" = ", 1)[0]
    require(
        s.g.blocks[switch][-1].startswith(f"switchInt(move {result})"),
        "ignored annotation equality",
    )
    for trace in s.segments(s.g.edges[switch]["0"], {}):
        require(
            trace[-2][0:2] == ("run", "Check")
            and trace[-2][2][0] == "CheckLambdaDomain.0",
            "different annotation bypassed its own formation check",
        )
    applications = s.resume("ApplyFunction")
    require(
        applications
        == {
            (
                ("require", "inferred"),
                ("push", "ApplyPair", ("ApplyFunction.1", "Pi.1")),
                ("run", "Check", ("ApplyFunction.1", "Pi.0")),
                ("dispatch",),
            ),
            (
                ("require", "inferred"),
                ("push", "ApplyArgument", ("Pi.0", "Pi.1", "ApplyFunction.1")),
                ("run", "Infer", ("ApplyFunction.1",)),
                ("dispatch",),
            ),
        },
        "application lost its actual argument or expected domain",
    )
    # Fix the conversion result to false and explore both loops' remaining
    # branches. No failed ordinary comparison may schedule another child.
    for tag in ("Annotation", "Argument", "Check"):
        start = s.arm(s.compared_switch, "Compared", tag)
        last = s.g.blocks[start][-1]
        m = re.match(r"switchInt\(move (_\d+)\)", last)
        require(
            m is not None
            and s.g.origin(m[1]).startswith("JudgmentValue::require_converted("),
            tag + " branches on another comparison",
        )
        false_edge = s.g.edges[start]["0"]
        require(not s.segments(false_edge, {}), "rejected comparison advanced " + tag)
