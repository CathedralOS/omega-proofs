"""Bind the physical leaf rules to the inputs and returned handles in rustc MIR."""

import re

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.typing.physical import operands


def function(mir, pattern):
    return only(
        re.findall(
            rf"^fn ({pattern}\([^\n]*?\) -> [^\n]+? \{{\n.*?^\}})$", mir, re.MULTILINE | re.DOTALL
        ),
        pattern,
    )


def call(g, name):
    return only(
        (
            m
            for pc in g.normal
            for line in g.blocks[pc]
            if (m := re.fullmatch(r"(_\d+) = " + name + r"\((.*?)\) -> \[.*\];", line))
        ),
        name,
    )


def arguments(g, invoked):
    return tuple(g.origin(x) for x in invoked[2].split(", "))


def returns(g, pattern):
    return only(
        (
            m
            for pc in g.normal
            for line in g.blocks[pc]
            if (m := re.fullmatch(pattern, line))
        ),
        pattern,
    )


def scheduled_leaf(drive):
    scheduled = call(drive, "infer_leaf_type")
    arena, context, node = arguments(drive, scheduled)
    clone = re.fullmatch(r"<typing::Context as Clone>::clone\(move (_\d+)\)", context)
    read = re.fullmatch(r"term::TermArena::get\(move (_\d+), move (_\d+)\)", node)
    current = drive.binding("current")
    require(
        arena == "_1"
        and clone
        and drive.origin(clone[1]) == "_2"
        and read
        and drive.origin(read[1]) == arena
        and drive.origin(read[2])
        == f"(({current} as Infer).0: arena::Handle<term::Term>)",
        "scheduled leaf did not read the current inference subject",
    )
    fetch_pc, fetched = only(
        (
            (pc, line.split(" = ", 1)[0])
            for pc in drive.normal
            for line in drive.blocks[pc]
            if f" = {node} -> " in line
        ),
        "scheduled leaf row fetch",
    )
    dispatch = drive.edges[fetch_pc]["return"]
    leaf_pc = only(
        (pc for pc in drive.normal if scheduled[0] in drive.blocks[pc]),
        "scheduled leaf call",
    )
    disc = only(
        (
            line.split(" = ", 1)[0]
            for line in drive.blocks[dispatch]
            if line.endswith(f" = discriminant({fetched});")
        ),
        "classification of the fetched leaf row",
    )
    require(
        drive.blocks[dispatch][-1].startswith(f"switchInt(move {disc}) -> ")
        and drive.edges[dispatch]["otherwise"] == leaf_pc,
        "scheduled leaf did not receive the row selected by dispatch",
    )
    return scheduled


def analyze(mir, typing, term):
    patterns = {
        "leaf": "infer_leaf_type",
        "lookup": r"typing::<impl [^\n]+>::lookup",
        "position": "binding_position",
        "successor": r"levels::<impl [^\n]+>::successor",
        "empty": "instantiate_levels",
        "public": "infer_type",
    }
    f = {n: Graph(function(mir, r)) for n, r in patterns.items()}
    lookup = f["lookup"]
    pos = f["position"]
    leaf = f["leaf"]
    depth = call(lookup, r"Vec::<Handle<Term>>::len")
    slot = call(lookup, r"<Vec<Handle<Term>> as Index<usize>>::index")
    place = arguments(lookup, depth)[0]
    require(
        place == "((*_1).0: std::vec::Vec<arena::Handle<term::Term>>)"
        and arguments(lookup, slot)
        == (place, lookup.origin(lookup.binding("position"))),
        "lookup did not index the caller's bindings",
    )
    choose = call(lookup, "binding_position")
    require(
        arguments(lookup, choose) == (lookup.origin(depth[1]), "_3"),
        "lookup used a different depth or index",
    )
    addition = call(pos, r"core::num::<impl u32>::checked_add")
    distance = arguments(pos, addition)
    require(distance[0] == "_2", "binding distance starts at another index")
    require(
        arguments(pos, call(pos, r"<usize as TryFrom<u32>>::try_from"))
        == (pos.origin(pos.binding("distance")),),
        "checked offset is not the binder distance",
    )
    require(
        arguments(pos, call(pos, r"core::num::<impl usize>::checked_sub"))[0] == "_1",
        "slot is not computed from context depth",
    )
    pair = returns(pos, r"(_\d+) = \(move (_\d+), move (_\d+)\);")
    require(
        [pos.origin(v) for v in pair.groups()[1:]]
        == [pos.origin(pos.binding(n)) for n in ("position", "distance")],
        "reversed lookup outputs",
    )
    returned = returns(pos, r"_0 = Option::<\(usize, u32\)>::Some\(move (_\d+)\);")
    require(returned[1] == pair[1], "wrong returned position pair")
    lifted = call(lookup, "shift")
    actual = arguments(lookup, lifted)
    require(
        actual[:3] == ("_2", lookup.origin(slot[1]), "const 0_u32"),
        "lookup shifted another type or cutoff",
    )
    require(
        returns(lookup, r"_0 = Option::<Handle<Term>>::Some\(move (_\d+)\);")[1]
        == lifted[1],
        "lookup did not return the physical shift result",
    )
    distance_arg = (
        "distance"
        if actual[3] == lookup.origin(lookup.binding("distance"))
        else actual[3].removeprefix("const ").removesuffix("_u32")
    )
    var = call(leaf, r"typing::Context::lookup")
    require(
        arguments(leaf, var) == ("_2", "_1", "((_3 as Variable).0: u32)"),
        "leaf ignored the supplied variable",
    )
    require(
        f"(move {var[1]},"
        in call(leaf, r"Option::<Handle<Term>>::ok_or::<CoreError>")[0],
        "leaf returned another lookup",
    )

    successor = call(f["successor"], r"core::num::<impl u32>::checked_add")
    value, increment = arguments(f["successor"], successor)
    require(
        " as Constant).0: u32)" in value
        and f"(move {successor[1]}, term::Level::Constant)"
        in call(f["successor"], r"Option::<u32>::map::<.*>")[0],
        "literal universe did not return its checked successor",
    )
    use = call(leaf, r"levels::<impl term::Level>::successor")
    require(
        "Sort::level(" in arguments(leaf, use)[0],
        "successor did not use the queried sort",
    )
    require(
        f"(move {use[1]},"
        in call(leaf, r"Option::<term::Level>::ok_or::<CoreError>")[0],
        "sort comparison used another successor",
    )

    wrap = call(leaf, r"Option::<term::Level>::ok_or::<CoreError>")
    unwrapped = returns(
        leaf,
        rf"(_\d+) = <Result<term::Level, CoreError> as Try>::branch\(move {wrap[1]}\) -> \[.*\];",
    )
    level_result = f"(({unwrapped[1]} as Continue).0: term::Level)"
    constructors = [
        m
        for pc in leaf.normal
        for line in leaf.blocks[pc]
        if (m := re.fullmatch(r"(_\d+) = Sort::Type\(move (_\d+)\);", line))
        and leaf.origin(m[2]) == level_result
    ]
    typed = only(constructors, "returned ordinary universe at the computed successor")
    sort_row = returns(leaf, rf"(_\d+) = Term::Sort\(move {typed[1]}\);")
    allocated = returns(
        leaf,
        rf"(_\d+) = term::TermArena::insert\(move _\d+, move {sort_row[1]}\) -> \[.*\];",
    )
    returns(
        leaf, rf"_0 = Result::<Handle<Term>, CoreError>::Ok\(move {allocated[1]}\);"
    )

    index = call(leaf, "Signature::get")
    ordinal = arguments(leaf, index)[1]
    inst = call(leaf, "instantiate_levels")
    inputs = arguments(leaf, inst)
    decl = leaf.binding("declaration")
    require(
        inputs[0] == "_1"
        and inputs[1] == f"((*{decl}).1: arena::Handle<term::Term>)"
        and leaf.origin(decl) == f"(({index[1]} as Some).0: &signature::Declaration)",
        "monomorphic constant selected a different annotation",
    )
    require(
        f"(move {inst[1]},"
        in call(leaf, r"Result::<Handle<Term>, u32>::map_err::<.*>")[0],
        "constant ignored the instantiation result",
    )
    args = call(leaf, r"<Vec<term::Level> as Deref>::deref")
    require(
        leaf.origin(args[1]) == inputs[2]
        and arguments(leaf, args)
        == ("((_3 as Constant).1: std::vec::Vec<term::Level>)",),
        "constant used different universe arguments",
    )
    empty = f["empty"]
    remap = call(empty, "remap")
    route = arguments(empty, remap)
    require(
        remap[1] == "_0" and route[:3] == ("_1", "_2", "const 0_u32"),
        "empty instantiation remapped a different root",
    )
    kind = re.fullmatch(
        r"Remapping::<'_>::Levels \{ arguments: move (_\d+) \}", route[3]
    )
    require(kind and empty.origin(kind[1]) == "_3", "different universe environment")
    dispatch = call(f["public"], "infer_leaf_type")
    require(
        dispatch[1] == "_0" and arguments(f["public"], dispatch)[:2] == ("_1", "_2"),
        "public inference did not forward the actual leaf result",
    )
    drive = Graph(driver_body(mir))
    scheduled = scheduled_leaf(drive)
    tag = returns(
        drive,
        rf"(_\d+) = <Result<Handle<Term>, CoreError> as Try>::branch\(move {scheduled[1]}\) -> \[.*\];",
    )
    delivered = f"(({tag[1]} as Continue).0: arena::Handle<term::Term>)"
    # The shared result register has producers in other arms. Read the actual
    # successful leaf block from its local definition, not a global SSA alias.
    slot = returns(drive, rf"(_\d+) = copy {re.escape(delivered)};")[1]
    block = only(
        (
            drive.blocks[i]
            for i in drive.normal
            if any(f" = copy {delivered};" in x for x in drive.blocks[i])
        ),
        "leaf result block",
    )
    forwarded = only(
        (m[1] for x in block if (m := re.fullmatch(rf"(_\d+) = copy {slot};", x))),
        "leaf payload",
    )
    require(
        any(
            x.endswith(f" = JudgmentValue::Inferred(move {forwarded});") for x in block
        ),
        "driver replaced the returned leaf handle",
    )

    observed = (
        distance[1].removeprefix("const ").removesuffix("_u32"),
        distance_arg,
        increment.removeprefix("const ").removesuffix("_u32"),
        "*declaration"
        if ordinal == "((_3 as Constant).0: u32)"
        else "0"
        if ordinal == "const 0_u32"
        else ordinal,
    )
    require(
        observed == operands(typing, term),
        "compiled leaf operands disagree with the physical proof",
    )
    return {
        "functions": {n: len(g.blocks) for n, g in f.items()},
        "physical_operands": observed,
    }


def check(mir, typing, term):
    report = analyze(mir, typing, term)
    lookup = function(mir, r"typing::<impl [^\n]+>::lookup")
    shift = call(Graph(lookup), "shift")
    args = shift[2].split(", ")
    args[-1] = "const 0_u32"
    bad = lookup.replace(shift[0], shift[0].replace(shift[2], ", ".join(args)))
    require(lookup != bad, "missing compiled lookup mutation")
    try:
        analyze(mir.replace(lookup, bad), typing, term)
    except ValueError as error:
        require(
            "compiled leaf operands disagree" in str(error),
            "unexpected lookup mutation failure",
        )
    else:
        raise ValueError("compiled driver accepted the wrong binder distance")
    body = driver_body(mir)
    drive = Graph(body)
    current = drive.binding("current")
    field = f"(({current} as Infer).0: arena::Handle<term::Term>)"
    original = drive.binding("operation")
    require(
        body.count("copy " + field + ";") == 1,
        "expected one read of the current Infer payload",
    )
    wrong = body.replace(
        "copy " + field + ";",
        f"copy (({original} as Infer).0: arena::Handle<term::Term>);",
    )
    try:
        scheduled_leaf(Graph(wrong))
    except ValueError as error:
        require(
            "current inference subject" in str(error),
            "unexpected scheduled subject mutation failure",
        )
    else:
        raise ValueError("scheduled leaf accepted the original operation's payload")
    report["negative_control"] = "shift at distance zero"
    report["scheduled_subject_control"] = (
        "original operation in place of current inference"
    )
    return report
