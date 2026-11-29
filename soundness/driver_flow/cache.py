"""Check the pair used by the actual cache lookup and remembered inference."""

import re

from soundness.driver_flow.envelope import require


def stored_pair(s, arg):
    pair = re.fullmatch(r"\(move (_\d+), move (_\d+)\)", s.g.origin(arg))
    require(pair is not None, "cache key is not a scope/handle pair")
    return tuple(s.field(a) for a in pair.groups())


def check_cache(s):
    g = s.g
    table = "HashMap::<(InferenceScope, Handle<Term>), Handle<Term>>::"
    read = g.find(table + "get::")
    write = g.find(table + "insert(")

    def args(pc):
        return re.findall(r"move (_\d+)", g.blocks[pc][-1].partition(" -> ")[0])

    cache, key = args(read)
    target, remembered, ty = args(write)
    require(
        g.origin(cache) == g.origin(target) and g.origin(cache).startswith("((*_5)."),
        "different inference cache",
    )
    scope, term = stored_pair(s, key)
    pre = s.segments(s.outer, {s.outer: s.arm(s.outer, "Operation", "Infer")}, True)
    require(
        (("push", "RememberInference", (scope, term)),) in pre and term == "Infer.0",
        "cached another input",
    )
    require(
        stored_pair(s, remembered) == ("RememberInference.0", "RememberInference.1")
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
