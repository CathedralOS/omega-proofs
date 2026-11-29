"""Follow the two type handles and the substituted operands through every ordinary application frame."""

import re
from pathlib import Path

from soundness.driver_flow.envelope import require
from soundness.driver_flow.handle_values import HANDLE, delivery, inputs
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.schedule import Schedule

HERE = Path(__file__).resolve().parent


def call(g, local, name):
    expression = g.origin(local)
    require(
        expression.startswith(name + "("), "expected " + name + ", found " + expression
    )
    return inputs(expression)


def success(g, value):
    field = re.fullmatch(r"\(\((_\d+) as Continue\)\.0: [^)]+\)", g.origin(value))
    require(field is not None, "expected the successful result payload")
    branch = g.origin(field[1])
    require(" as Try>::branch(" in branch, "ignored the operation's result")
    return only(inputs(branch), "tested Result")


def constructor(s, name):
    return only(
        (
            line
            for pc in s.g.normal
            for line in s.g.blocks[pc]
            if name + " {" in line and " = " in line
        ),
        name,
    )


def result(s, variant, fields):
    g = s.g

    # The discriminating source fields must belong to the actual popped frame.
    def source(var):
        value = g.origin(var)
        if value == s.inferred and variant == "ApplyArgument":
            return "argumentType"
        match = re.fullmatch(
            r"\(\((_\d+) as " + variant + r"\)\.(\d+): " + re.escape(HANDLE) + r"\)",
            value,
        )
        require(
            match
            and (
                match[1] == s.frame
                if variant != "Argument"
                else g.origin(match[1])
                == f"(({g.origin(s.frame)} as Compared).0: typing::judgments::Compared)"
            ),
            "application used another pending frame: " + value,
        )
        return fields[int(match[2])]

    return source


def checked_transfer(s, frame, push, op):
    path = only(s.resume(frame), frame + " successful path")
    require(
        [ev[0] for ev in path] == ["require", "push", "run", "dispatch"]
        and path[1][1] == push
        and path[2][1] == op,
        frame + " changed its continuation",
    )
    return path[2][2]


def routing(s):
    g = s.g
    get_args = inputs(constructor(s, ">::ApplyArgument"))

    def product_field(local, position):
        f = re.fullmatch(
            r"\(\((_\d+) as Pi\)\." + str(position) + ": " + re.escape(HANDLE) + r"\)",
            g.origin(local),
        )
        require(f is not None, "application changed the exposed Pi field")
        arena, head = call(g, f[1], "term::TermArena::get")
        require(g.origin(arena) == "_1", "application Pi came from another arena")
        arena, signature, ty, budget = call(g, success(g, head), "weak_head_normalize")
        require(
            g.origin(arena) == "_1"
            and g.origin(ty) == s.inferred
            and g.origin(budget) == g.binding("budget"),
            "application normalized another function type",
        )
        require(
            g.origin(
                only(
                    call(g, signature, "typing::Context::signature"),
                    "signature context",
                )
            )
            == g.origin(s.context),
            "application normalized under another signature",
        )

    product_field(get_args[0], 0)
    product_field(get_args[1], 1)
    require(
        g.origin(get_args[2]) == f"(({s.frame} as ApplyFunction).1: {HANDLE})",
        "application substituted another supplied argument",
    )
    domain_site = constructor(s, ">::ApplyDomain")
    saved = [
        result(s, "ApplyArgument", ("domain", "codomain", "argument"))(x)
        for x in inputs(domain_site)
    ]
    require(
        checked_transfer(s, "ApplyArgument", "ApplyDomain", "Infer")
        == ("ApplyArgument.0",),
        "application inferred another domain",
    )
    compared = [
        result(s, "ApplyDomain", saved)(x)
        for x in inputs(constructor(s, "Compared::Argument"))
    ]
    transfer = checked_transfer(s, "ApplyDomain", "Compared", "Convert")
    query = only(
        (
            args
            for pc in g.normal
            for line in g.blocks[pc]
            if "Query::<'_>::ordinary(" in line
            and (args := inputs(line))
            and s.field(args[0]).startswith("ApplyDomain.")
        ),
        "application query",
    )
    require(
        transfer
        == (
            f"Query::ordinary({s.field(query[0])},{s.field(query[1])},{g.origin(query[2])})",
        ),
        "application submitted another query",
    )
    left, right = (result(s, "ApplyDomain", saved)(i) for i in query[:2])
    arena, row = call(g, query[2], "term::TermArena::insert")
    sh = only(call(g, row, "Term::Sort"), "inserted sort")
    a, ctx, d, k, budget = call(g, success(g, sh), "inferred_sort")
    require(
        g.origin(arena) == g.origin(a) == "_1"
        and g.origin(ctx) == g.origin(s.context)
        and g.origin(k) == s.inferred
        and result(s, "ApplyDomain", saved)(d) == "domain"
        and g.origin(budget) == g.binding("budget"),
        "application compared under another shared sort",
    )
    start = s.arm(s.compared_switch, "Compared", "Argument")
    require(
        not s.segments(g.edges[start]["0"], {}), "refused argument comparison advanced"
    )
    _, handle = delivery(s, g.edges[start]["otherwise"])
    arena, b, x = call(g, handle, "substitute")
    require(g.origin(arena) == "_1", "application substituted in another arena")
    body, arg = (result(s, "Argument", compared)(i) for i in (b, x))
    return (body, arg, left, right), domain_site


def certificate(roles):
    source = (HERE / "ApplicationOperands.lean.in").read_text(encoding="utf8")
    for key, role in zip(("BODY", "ARG", "LEFT", "RIGHT"), roles, strict=True):
        source = source.replace("@" + key + "@", role)
    return source


def check_application(lean, out, s, body, typing, term, run_lean, change_block):
    roles, site = routing(s)
    run_lean(lean, out, "ApplicationOperands", certificate(roles))
    # Preserve the words at both substitution sites and all judgment kinds.
    # Corrupt only the earlier transfer after returning the argument's type.
    pc = s.g.find(site)
    _, codomain, _, _ = inputs(site)
    domain = inputs(site)[0]
    changed = change_block(
        body,
        s,
        pc,
        lambda text: text.replace(
            "codomain: move " + codomain, "codomain: move " + domain
        ),
    )
    bad, _ = routing(Schedule(Graph(changed), typing, term))
    require(
        bad == ("domain", "argument", "argumentType", "domain"),
        "wrong codomain did not reach substitution",
    )
    run_lean(lean, out, "MixApplicationFields", certificate(bad), "Tactic `rfl` failed")
    return dict(
        zip(
            (
                "substitution_body",
                "substitution_argument",
                "comparison_left",
                "comparison_right",
            ),
            roles,
            strict=True,
        )
    )
