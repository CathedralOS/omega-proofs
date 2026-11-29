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
