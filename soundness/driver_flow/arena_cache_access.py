"""Account for every instruction that can use a borrow of the driver's inference cache."""

import re
from collections import Counter, defaultdict
from dataclasses import dataclass

from soundness.driver_flow.mir import Graph, driver_body, only

CALL_END = r" -> \[return: bb\d+, unwind(?:: bb\d+| continue| unreachable| terminate\(cleanup\))\];"
HANDLE = "arena::Handle<term::Term>"
SCOPE = "typing::judgments::InferenceScope"
TYPES = f"std::collections::HashMap<({SCOPE}, {HANDLE}), {HANDLE}>"
SCOPES = f"std::collections::HashMap<({SCOPE}, {HANDLE}), {SCOPE}>"
ACTIVE = f"std::vec::Vec<({HANDLE}, {SCOPE})>"
TABLE_CALL = "HashMap::<(InferenceScope, Handle<Term>), Handle<Term>>::"
SCOPE_CALL = "HashMap::<(InferenceScope, Handle<Term>), InferenceScope>::"
VEC = "Vec::<(Handle<Term>, InferenceScope)>::"

# $ denotes the tracked reference, ? another local. A call template ends in
# " ->" and must match the entire call, including all argument positions.
DRIVER = {
    "driver": [
        ("&mut (*$)", "scope self"),
        (f"&((*$).3: {TYPES})", "shared types"),
        (f"&mut ((*$).3: {TYPES})", "mutable types"),
    ],
    "scope self": [("InferredTypes::scope(move $, move ?) ->", None)],
    "shared types": [
        (
            TABLE_CALL + "get::<(InferenceScope, Handle<Term>)>(move $, move ?) ->",
            "lookup",
        )
    ],
    "mutable types": [(TABLE_CALL + "insert(move $, move ?, move ?) ->", None)],
    "lookup": [
        ("discriminant($)", None),
        (f"no_retag copy (($ as Some).0: &{HANDLE})", "cached reference"),
    ],
    "cached reference": [("copy (*$)", None)],
}


def scope_rules(closure):
    return {
        "scope": [
            ("copy ((*$).0: usize)", None),
            (f"&((*$).1: {SCOPES})", "scope map"),
            (f"&mut ((*$).1: {SCOPES})", "mutable scope map"),
            (f"&((*$).2: {ACTIVE})", "active vector"),
            (f"&mut ((*$).2: {ACTIVE})", "mutable active vector"),
        ],
        "scope map": [(SCOPE_CALL + "len(move $) ->", None)],
        "mutable scope map": [(SCOPE_CALL + "entry(move $, move ?) ->", "entry")],
        "entry": [
            (
                "std::collections::hash_map::Entry::<'_, (InferenceScope, Handle<Term>), InferenceScope>::or_insert(move $, move ?) ->",
                "interned number",
            )
        ],
        "interned number": [("copy (*$)", None)],
        "active vector": [
            (VEC + "len(move $) ->", None),
            (
                "<Vec<(Handle<Term>, InferenceScope)> as Index<usize>>::index(move $, move ?) ->",
                "active pair",
            ),
            (
                "<Vec<(Handle<Term>, InferenceScope)> as Deref>::deref(move $) ->",
                "active slice",
            ),
        ],
        "mutable active vector": [
            (VEC + "truncate(move $, move ?) ->", None),
            (VEC + "push(move $, move ?) ->", None),
        ],
        "active pair": [(f"&((*$).0: {HANDLE})", "active handle")],
        "active handle": [("<Handle<Term> as PartialEq>::eq(move $, move ?) ->", None)],
        "active slice": [("&(*$)", "slice borrow")],
        "slice borrow": [
            (
                "core::slice::<impl [(Handle<Term>, InferenceScope)]>::last(move $) ->",
                "last pair",
            )
        ],
        "last pair": [
            (
                f"Option::<&(Handle<Term>, InferenceScope)>::map_or::<InferenceScope, {closure}>(move $, move ?, move ?) ->",
                None,
            )
        ],
    }


@dataclass(frozen=True)
class Instruction:
    block: int
    index: int
    text: str


def inspect(graph, root, role, rules, repeats=None):
    """Follow the borrow until its last use, including unwind and error blocks."""
    mentions = defaultdict(list)
    for pc, block in graph.blocks.items():
        for index, text in enumerate(block):
            if re.fullmatch(r"Storage(?:Live|Dead)\(_\d+\);", text):
                continue
            for local in set(re.findall(r"\b_\d+\b", text)):
                mentions[local].append(Instruction(pc, index, text))

    pending = [(root, role, None)]
    visited = set()
    sites = defaultdict(list)
    while pending:
        local, kind, definition = pending.pop()
        if local in visited:
            raise ValueError(f"multiple origins for {kind} {local}")
        visited.add(local)
        for site in mentions[local]:
            if site == definition:
                continue
            # The destination and every argument count. A second appearance in
            # the same instruction could transfer the borrow elsewhere.
            if len(re.findall(rf"\b{local}\b", site.text)) != 1:
                raise ValueError(
                    f"unaccounted {kind} use in bb{site.block}: {site.text}"
                )
            for template, child in rules[kind]:
                rhs = (
                    re.escape(template.removesuffix(" ->"))
                    .replace(r"\$", local)
                    .replace(r"\?", r"_\d+")
                )
                end = CALL_END if template.endswith(" ->") else ";"
                match = re.fullmatch(r"(_\d+) = " + rhs + end, site.text)
                if match:
                    sites[kind, template].append(site)
                    if child is not None:
                        pending.append((match[1], child, site))
                    break
            else:
                raise ValueError(
                    f"unaccounted {kind} use in bb{site.block}: {site.text}"
                )
    expected = Counter(
        {(k, t): 1 for k, transitions in rules.items() for t, _ in transitions}
    )
    expected.update(repeats or {})
    actual = Counter({key: len(lines) for key, lines in sites.items()})
    if actual != expected:
        raise ValueError(
            f"cache access multiplicity changed: missing {expected - actual}, extra {actual - expected}"
        )
    return sites


def argument(graph, ty):
    return only(
        re.findall(
            r"(_\d+): " + re.escape(ty) + r"(?=[,)])", graph.header.splitlines()[0]
        ),
        ty,
    )


def method(mir, signature, name):
    return Graph(
        only(
            re.findall(
                r"^fn ([^\n]*" + signature + r"[^\n]* \{\n.*?^\})$",
                mir,
                re.MULTILINE | re.DOTALL,
            ),
            name,
        )
    )


def checked_driver(body):
    graph = Graph(body)
    cache = argument(graph, "&mut InferredTypes")
    sites = inspect(graph, cache, "driver", DRIVER)
    return graph, sites


def check(mir):
    """Verify the compiled cache footprint and replay controls on this MIR."""
    body = driver_body(mir)
    graph, sites = checked_driver(body)
    scope = method(mir, r"::scope\(_\d+: &mut InferredTypes,", "scope")
    callback = method(mir, r"::scope::\{closure#0\}\(", "scope number callback")
    closure = only(
        re.findall(r"\{closure@[^}\n]+\}", callback.header.splitlines()[0]),
        "scope callback type",
    )
    inspect(
        callback,
        argument(callback, "&(Handle<Term>, InferenceScope)"),
        "pair",
        {"pair": [(f"copy ((*$).1: {SCOPE})", None)]},
    )
    rules = scope_rules(closure)
    inspect(
        scope,
        argument(scope, "&mut InferredTypes"),
        "scope",
        rules,
        {
            ("scope", f"&((*$).2: {ACTIVE})"): 2,
            ("scope", f"&mut ((*$).2: {ACTIVE})"): 1,
        },
    )
    controls(body, graph, sites)
    return {
        "driver_blocks": len(graph.blocks),
        "scope_blocks": len(scope.blocks),
        "scope_callback_blocks": len(callback.blocks),
        "driver_cache_operations": ["scope", "get", "insert"],
    }


def controls(body, graph, sites):
    """The original lookup, store and scope calls remain present in each control."""

    def line(role):
        return only(
            (site for (k, _), values in sites.items() if k == role for site in values),
            role,
        )

    def reject(changed, reason):
        try:
            checked_driver(changed)
        except ValueError as error:
            if reason in str(error):
                return
            raise ValueError(
                f"cache control failed for a different reason: {error}"
            ) from error
        raise ValueError(f"cache footprint accepted control: {reason}")

    root = argument(graph, "&mut InferredTypes")
    fresh = max(int(n) for n in re.findall(r"\b_(\d+)\b", body)) + 1
    alias, result = f"_{fresh}", f"_{fresh + 1}"
    continuation = max(graph.blocks) + 1

    # Keep the original get in its own continuation. These calls also come
    # from compiling clear() and black_box(&inferred_types.types) in Rust.
    lookup = line("shared types").text
    unwind = lookup[lookup.index(", unwind") :]
    marker = "    bb0: {"
    for borrow, method, result_type, role in [
        ("&mut ", TABLE_CALL + "clear", "()", "mutable types"),
        (
            "&",
            "std::hint::black_box::<&HashMap<(InferenceScope, Handle<Term>), Handle<Term>>>",
            "&" + TYPES,
            "shared types",
        ),
    ]:
        changed = body.replace(
            marker,
            f"    let {alias}: {borrow}{TYPES};\n    let {result}: {result_type};\n\n"
            + marker,
            1,
        )
        call = (
            f"{alias} = {borrow}((*{root}).3: {TYPES});\n"
            f"        {result} = {method}(move {alias}) -> [return: bb{continuation}{unwind}\n"
            f"    }}\n\n    bb{continuation}: {{\n        "
        )
        # The original receiver is already live at the get. Introduce the new
        # borrow immediately *before* it, so the mutable clear may run first.
        shared_borrow = only(
            sites["driver", f"&((*$).3: {TYPES})"], "shared table borrow"
        ).text
        reject(
            changed.replace(shared_borrow, call + shared_borrow, 1),
            f"unaccounted {role} use",
        )

    # Copy the interior reference before its pointee is read. This third
    # control checks that following aliases continues past the map's get.
    pointee = line("cached reference").text
    ref = only(re.findall(r"\(\*(_\d+)\)", pointee), "stored handle reference")
    changed = body.replace(marker, f"    let {alias}: &{HANDLE};\n\n" + marker, 1)
    reject(
        changed.replace(pointee, f"{alias} = copy {ref};\n        " + pointee, 1),
        "unaccounted cached reference use",
    )
