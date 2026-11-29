"""Check the compiled arity guard, every caller-supplied level, and parameter lookup."""

import re

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, only
from soundness.typing.compiled_leaf import arguments, call, function, returns


def pc_of(g, instruction):
    return only((pc for pc in g.normal if instruction in g.blocks[pc]), instruction)


def branch(g, pc, value):
    """Resolve the direct switch on this value or its discriminant."""
    terminator = g.blocks[pc][-1]
    tested = re.fullmatch(r"switchInt\(move (_\d+)\) -> \[.*\];", terminator)
    require(
        tested
        and (
            tested[1] == value
            or f"{tested[1]} = discriminant({value});" in g.blocks[pc]
        ),
        "compiled scope route tested another operand",
    )
    return g.edges[pc]


def validation(mir):
    leaf = Graph(function(mir, "infer_leaf_type"))
    args = "((_3 as Constant).1: std::vec::Vec<term::Level>)"
    supplied = call(leaf, r"<&Vec<term::Level> as IntoIterator>::into_iter")
    next_item = call(leaf, r"<std::slice::Iter<'_, term::Level> as Iterator>::next")
    require(
        arguments(leaf, supplied) == (args,)
        and arguments(leaf, next_item) == (leaf.origin(supplied[1]),),
        "constant did not iterate its supplied universe arguments",
    )
    ne = returns(leaf, r"(_\d+) = Ne\(move (_\d+), move (_\d+)\);")
    length = leaf.origin(ne[2])
    declared = re.fullmatch(r"(_\d+) as usize \(IntToInt\)", leaf.origin(ne[3]))
    require(
        length.startswith("Vec::<term::Level>::len(")
        and leaf.origin(re.search(r"move (_\d+)", length)[1]) == args
        and declared
        and leaf.origin(declared[1]) == f"((*{leaf.binding('declaration')}).0: u32)",
        "arity guard compared other arguments or another declaration",
    )
    routes = branch(leaf, pc_of(leaf, ne[0]), ne[1])
    require(
        routes["0"] == pc_of(leaf, supplied[0]),
        "arity mismatch can start instantiation",
    )

    def refused(pc):
        if any(
            "Result::<Handle<Term>, CoreError>::Err(" in line
            or "as FromResidual" in line
            for line in leaf.blocks[pc]
        ):
            return "error"
        if leaf.blocks[pc][-1] == "return;" or pc == pc_of(leaf, supplied[0]):
            return "unsafe"
        return None

    require(
        leaf.walk(routes["otherwise"], refused) == {"error"},
        "arity mismatch can return success",
    )
    next_pc = pc_of(leaf, next_item[0])
    require(
        leaf.walk(
            leaf.edges[pc_of(leaf, supplied[0])]["return"],
            lambda pc: (
                "next"
                if pc == next_pc
                else "early"
                if leaf.blocks[pc][-1] == "return;"
                else None
            ),
        )
        == {"next"},
        "argument iteration terminated early",
    )
    routes = branch(leaf, leaf.edges[next_pc]["return"], next_item[1])
    scope_call = leaf.blocks[routes["1"]][-1]
    caller = re.fullmatch(
        r"(_\d+) = typing::Context::level_arity\(move (_\d+)\) -> .*;", scope_call
    )
    require(
        caller and leaf.origin(caller[2]) == "_2",
        "argument checked under a different universe telescope",
    )
    checker_pc = leaf.edges[routes["1"]]["return"]
    checker = re.fullmatch(
        r"(_\d+) = check_level\(move (_\d+), move (_\d+)\) -> .*;",
        leaf.blocks[checker_pc][-1],
    )
    require(
        checker
        and leaf.origin(checker[2]) == leaf.origin(caller[1])
        and leaf.origin(checker[3]) == f"(({next_item[1]} as Some).0: &term::Level)",
        "scope check used another argument or arity",
    )
    t = leaf.edges[checker_pc]["return"]
    checked = returns(
        leaf,
        rf"(_\d+) = <Result<\(\), CoreError> as Try>::branch\(move {checker[1]}\) -> .*;",
    )
    require(pc_of(leaf, checked[0]) == t, "scope check result was discarded")
    resumed = branch(leaf, leaf.edges[t]["return"], checked[1])
    require(
        leaf.targets(resumed["0"]) == [next_pc]
        and leaf.walk(resumed["1"], refused) == {"error"},
        "scope check did not refuse failure or continue to the next argument",
    )
    deref = call(leaf, r"<Vec<term::Level> as Deref>::deref")
    invoke = call(leaf, "instantiate_levels")
    require(
        routes["0"] == pc_of(leaf, deref[0])
        and leaf.edges[routes["0"]]["return"] == pc_of(leaf, invoke[0])
        and arguments(leaf, deref) == (args,)
        and arguments(leaf, invoke)[2] == leaf.origin(deref[1]),
        "instantiation did not use the entire scope-checked slice",
    )

    lookup = Graph(function(mir, r"instantiate_level::\{closure#0\}"))
    at = call(lookup, r"<usize as TryFrom<u32>>::try_from")
    fallback = call(lookup, r"Result::<usize, TryFromIntError>::unwrap_or")
    get = call(lookup, r"core::slice::<impl \[term::Level\]>::get::<usize>")
    cloned = call(lookup, r"Option::<&term::Level>::cloned")
    returned = call(lookup, r"Option::<term::Level>::ok_or::<u32>")
    require(
        arguments(lookup, at) == ("_2",)
        and arguments(lookup, fallback)
        == (lookup.origin(at[1]), "const core::num::<impl usize>::MAX")
        and arguments(lookup, get)
        == ("((*_1).0: &[term::Level])", lookup.origin(fallback[1]))
        and arguments(lookup, cloned) == (lookup.origin(get[1]),)
        and returned[1] == "_0"
        and arguments(lookup, returned) == (lookup.origin(cloned[1]), "_2"),
        "parameter did not select its own universe argument",
    )
    return {"leaf_blocks": len(leaf.blocks), "lookup_blocks": len(lookup.blocks)}


def check(mir):
    report = validation(mir)
    original = function(mir, r"instantiate_level::\{closure#0\}")
    read = call(Graph(original), r"<usize as TryFrom<u32>>::try_from")
    changed = original.replace(read[0], read[0].replace(read[2], "const 0_u32"))
    require(original != changed, "missing compiled index operand")
    try:
        validation(mir.replace(original, changed))
    except ValueError as error:
        require(
            "own universe argument" in str(error), "unexpected parameter lookup failure"
        )
    else:
        raise ValueError("compiled lookup accepted a discarded parameter index")
    return report
