"""Verify the handle operands of the ordinary normalizer's physical operations."""

import re

from soundness.driver_flow.mir import only
from soundness.driver_flow.signature_mir import State, execute, function, require
from soundness.typing.compiled_leaf import arguments, call, returns


def result_source(graph, temp, name):
    prefix = name + "("
    value = graph.origin(temp)
    require(
        value.startswith(prefix) and value.endswith(")"),
        f"expected {name}, got {value}",
    )
    return tuple(graph.origin(arg) for arg in value[len(prefix) : -1].split(", "))


def delta_return(graph, inst, current, focus_row):
    """Follow map_err and ? from the remap call to the next descent or error return."""
    pc = only((n for n in graph.normal if inst[0] in graph.blocks[n]), "empty instantiation site")
    pc = graph.edges[pc]["return"]
    mapped = re.fullmatch(
        r"(_\d+) = Result::<Handle<Term>, u32>::map_err::<.*>\(move (_\d+), move _\d+\) -> .*",
        graph.blocks[pc][-1],
    )
    require(mapped and mapped[2] == inst[1], "delta mapped a different remap result")
    pc = graph.edges[pc]["return"]
    branch = re.fullmatch(r"(_\d+) = <Result<Handle<Term>, CoreError> as Try>::branch\(move (_\d+)\) -> .*",
                          graph.blocks[pc][-1])
    require(branch and branch[2] == mapped[1], "delta inspected a different result")
    pc = graph.edges[pc]["return"]
    switch = re.fullmatch(r"switchInt\(move (_\d+)\) -> .*", graph.blocks[pc][-1])
    require(switch and graph.origin(switch[1]) == f"discriminant({branch[1]})", "delta switched on another result")
    success, error = (graph.edges[pc][tag] for tag in ("0", "1"))
    focus = only((line for line in graph.blocks[success] if line.startswith(current + " = ")), "new delta focus")
    rhs = focus.split(" = ", 1)[1].removesuffix(";")
    require(graph.origin(rhs) == f"(({branch[1]} as Continue).0: arena::Handle<term::Term>)",
            "delta discarded the successful body handle")
    observed = only((n for n in graph.normal if any(line.startswith(focus_row + " = term::TermArena::get(")
                                                     for line in graph.blocks[n])), "descent read")
    def boundary(n):
        if n == observed:
            return "descend"
        if any(line.startswith((current + " = ", "_0 = ")) for line in graph.blocks[n]):
            return "replaced"
        if graph.blocks[n][-1] == "return;":
            return "returned"
        return None

    require(graph.walk(graph.edges[success]["return"], boundary) == {"descend"},
            "delta did not resume descent with the returned body")
    residual = re.fullmatch(r"_0 = <Result<Handle<Term>, CoreError> as FromResidual<Result<!, CoreError>>>"
                            r"::from_residual\(move (_\d+)\) -> .*", graph.blocks[error][-1])
    require(residual and graph.origin(residual[1]) == f"(({branch[1]} as Break).0: std::result::Result<!, typing::CoreError>)"
            and graph.walk(graph.edges[error]["return"], boundary) == {"returned"},
            "failed delta instantiation did not return its error")


def check(mir):
    graph = function(mir, "weak_head_normalize_retaining")
    current = graph.binding("current")
    stack = graph.binding("frames")
    substitute = call(graph, "substitute")
    arena, body, arg = arguments(graph, substitute)
    pair = only(
        re.findall(
            r"\(\(\((_[0-9]+)\.1: term::Term\) as Lambda\)\.1: arena::Handle<term::Term>\)",
            body,
        ),
        "lambda body slot",
    )
    require(
        arena == "_1"
        and arg == f"((({pair}.0: term::Term) as Apply).1: arena::Handle<term::Term>)",
        "beta did not use the saved application's argument",
    )
    frame, focus = only(
        re.findall(r"^\(move (_\d+), move (_\d+)\)$", graph.origin(pair)),
        "parent and focus",
    )
    parent = result_source(graph, frame, "term::TermArena::get")
    require(
        result_source(graph, focus, "term::TermArena::get") == ("_1", current)
        and parent[0] == "_1",
        "beta inspected another focus",
    )
    popped = only(
        re.findall(
            r"^\(\(\((_[0-9]+) as Some\)\.0: \(arena::Handle<term::Term>, usize\)\)\.0: arena::Handle<term::Term>\)$",
            parent[1],
        ),
        "popped parent",
    )
    stack_ref = only(
        re.findall(
            r"^Vec::<\(Handle<Term>, usize\)>::pop\(move (_\d+)\)$",
            graph.origin(popped),
        ),
        "popped stack reference",
    )
    require(graph.defs[stack_ref] == {f"&mut {stack}"}, "beta used another frame stack")
    rebuilt = call(graph, "replace_head_focus")
    slot = f"((({popped} as Some).0: (arena::Handle<term::Term>, usize)).1: usize)"
    require(
        arguments(graph, rebuilt) == ("_1", parent[1], slot, current),
        "rebuild changed application parent, slot or focus",
    )
    for invoked in (substitute, rebuilt):
        at = only(
            (pc for pc in graph.normal if invoked[0] in graph.blocks[pc]),
            "operation site",
        )
        after = graph.edges[at]["return"]
        require(
            f"{current} = move {invoked[1]};" in graph.blocks[after],
            "discarded the physical step result",
        )
    decl = call(graph, "Signature::get")
    sig, ordinal = arguments(graph, decl)
    case = only(
        re.findall(r"^\(\((_[0-9]+) as Constant\)\.0: u32\)$", ordinal),
        "constant ordinal",
    )
    require(
        sig == "_2"
        and result_source(graph, case, "term::TermArena::get") == ("_1", current),
        "unfolded another constant",
    )
    inst = call(graph, "instantiate_levels")
    heap, meaning, levels = arguments(graph, inst)
    row = only(
        re.findall(
            r"^\(\(\(\(\*(_\d+)\)\.2: std::option::Option<arena::Handle<term::Term>>\) as Some\)\.0: arena::Handle<term::Term>\)$",
            meaning,
        ),
        "definition body slot",
    )
    deref = only(
        re.findall(r"^<Vec<term::Level> as Deref>::deref\(move (_\d+)\)$", levels),
        "supplied universe levels",
    )
    require(
        heap == "_1"
        and graph.origin(row) == f"(({decl[1]} as Some).0: &signature::Declaration)"
        and graph.origin(deref)
        == f"(({case} as Constant).1: std::vec::Vec<term::Level>)",
        "delta changed the declaration body or levels",
    )
    delta_return(graph, inst, current, case)
    returned = returns(
        graph, r"_0 = Result::<Handle<Term>, CoreError>::Ok\(move (_\d+)\);"
    )
    require(
        graph.origin(returned[1]) == current, "normalizer returned a different focus"
    )

    wrapper = function(mir, "weak_head_normalize")
    predicate = function(mir, "weak_head_normalize::{closure#0}")
    capture = only(
        re.findall(r"&\{closure@([^}]+)\}", predicate.header),
        "retention predicate type",
    )
    retaining = call(
        wrapper,
        r"weak_head_normalize_retaining::<\{closure@" + re.escape(capture) + r"\}>",
    )
    require(
        arguments(wrapper, retaining)
        == (
            "_1",
            "_2",
            "_3",
            "_4",
            "const conversion::weak_head_normalize::promoted[0]",
        )
        and retaining[1] == "_0"
        and execute(predicate, State({"_1": "capture", "_2": "index"})) is False,
        "ordinary normalization changed its input, result or retention predicate",
    )
