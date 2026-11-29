"""Check the pair used by the actual cache lookup and remembered inference."""

import re
from typing import NamedTuple

from soundness.driver_flow.envelope import require


def stored_pair(g, arg):
    pair = re.fullmatch(r"\(move (_\d+), move (_\d+)\)", g.origin(arg))
    require(pair is not None, "cache key is not a scope/handle pair")
    return pair.groups()


class Access(NamedTuple):
    read: int
    write: int
    query: tuple
    remembered: tuple
    stored: str
    methods: bool

def access(g):
    def args(pc):
        return re.findall(r"move (_\d+)", g.blocks[pc][-1].partition(" -> ")[0])

    methods = any(" = InferredTypes::get(" in g.blocks[pc][-1] for pc in g.normal)
    if methods:
        read, write = g.find(" = InferredTypes::get("), g.find(" = InferredTypes::insert(")
        cache, sc, term = args(read)
        target, prior_sc, original, ty = args(write)
        query, remembered = (sc, term), (prior_sc, original)
        valid = g.origin(cache) == g.binding("inferred_types")
    else:
        table = "HashMap::<(InferenceScope, Handle<Term>), Handle<Term>>::"
        read, write = g.find(table + "get::"), g.find(table + "insert(")
        cache, key = args(read)
        target, saved, ty = args(write)
        query, remembered = stored_pair(g, key), stored_pair(g, saved)
        valid = g.origin(cache).startswith(f"((*{g.binding('inferred_types')}).")
    require(
        valid and g.origin(cache) == g.origin(target),
        "different inference cache",
    )
    return Access(read, write, query, remembered, ty, methods)


def check_cache(s):
    g = s.g
    read, write, key, remembered, ty, _ = access(g)
    scope, term = map(s.field, key)
    pre = s.segments(s.outer, {s.outer: s.arm(s.outer, "Operation", "Infer")}, True)
    require(
        (("push", "RememberInference", (scope, term)),) in pre and term == "Infer.0",
        "cached another input",
    )
    require(
        tuple(map(s.field, remembered)) == ("RememberInference.0", "RememberInference.1")
        and s.field(ty) == "inferred",
        "wrong cache insertion",
    )
    cache_result = g.blocks[read][-1].split(" = ", 1)[0]
    cache_switch = g.edges[read]["return"]
    require(
        g.blocks[cache_switch][-2].endswith(" = discriminant(" + cache_result + ");"),
        "lookup did not control hit",
    )
    checked = g.walk(
        g.edges[cache_switch]["1"],
        lambda pc: (
            "hit"
            if pc == s.op_switch
            else "miss"
            if any(e[:2] == ("push", "RememberInference") for e in s.events[pc])
            else g.result_class(pc)
        ),
    )
    require(checked == {"hit"}, "cache hit passed through a miss")
    hit = [
        (pc, e)
        for pc in g.normal
        for e in s.events[pc]
        if e[:2] == ("run", "ReusedInference")
    ]
    require(
        len(hit) == 1 and hit[0][1][2] == ("Some.0",), "hit reused the wrong judgment"
    )
    require(
        g.walk(
            g.edges[cache_switch]["1"],
            lambda pc: (
                "reuse"
                if pc == hit[0][0]
                else "dispatch"
                if pc == s.op_switch
                else g.result_class(pc)
            ),
        )
        == {"reuse"},
        "cache hit did not install the cached type",
    )
    # Each remembered type is inserted before its result is delivered.
    pop_arm = s.arm(s.frame_switch, "Pending", "RememberInference")
    require(
        g.walk(
            pop_arm,
            lambda pc: (
                "insert"
                if pc == write
                else "loop"
                if pc in {s.pop, s.outer}
                else g.result_class(pc)
            ),
        )
        == {"insert"},
        "remembered type not inserted",
    )
    require(
        any(d == "InferenceScope(const 0_usize)" for d in g.defs[scope])
        and len(g.defs[scope]) == 2,
        "scope lacks distinct empty and current-context cases",
    )
    scope_call = next(
        (d for d in g.defs[scope] if d.startswith("InferredTypes::scope(")), None
    )
    require(scope_call is not None, "open term did not use the context scope")
    context_arg = re.findall(r"move (_\d+)", scope_call)[1]
    require(
        g.origin(context_arg) == g.origin(s.context),
        "cache chose another binding context",
    )
