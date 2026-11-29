"""Follow the physical type handle through the compiled inference cache."""

import re
from pathlib import Path

from soundness.driver_flow.cache import stored_pair
from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.schedule import Schedule

HERE = Path(__file__).resolve().parent
TABLE = "HashMap::<(InferenceScope, Handle<Term>), Handle<Term>>::"
HANDLE = "arena::Handle<term::Term>"


def method(mir, name, signature):
    return only(
        re.findall(
            r"^fn (judgments::<impl at [^\n]*?>::"
            + name
            + re.escape(signature)
            + r" \{\n.*?^\})$",
            mir,
            re.MULTILINE | re.DOTALL,
        ),
        name,
    )


def inputs(call):
    return re.findall(r"(?:move|copy) (_\d+)", call.partition(" -> ")[0])


def uses(g, var):
    return [
        (pc, line)
        for pc in g.normal
        for line in g.blocks[pc]
        if not line.startswith("Storage") and re.search(rf"\b{var}\b", line)
    ]


def check_aliases(s, mir, read, write):
    g = s.g
    cache = g.binding("inferred_types")
    scope = g.find(" = InferredTypes::scope(")
    field = g.origin(inputs(g.blocks[read][-1])[0])
    require(field.startswith(f"((*{cache}).3: "), "inference table field changed")
    permitted = {scope: f"&mut (*{cache})", read: "&" + field, write: "&mut " + field}
    sites = []
    for pc, line in uses(g, cache):
        require(pc in permitted, "driver inference table escapes")
        borrow, rhs = line.removesuffix(";").split(" = ")
        require(rhs == permitted[pc], "driver inference table escapes")
        require(
            uses(g, borrow) == [(pc, line), (pc, g.blocks[pc][-1])]
            and inputs(g.blocks[pc][-1])[0] == borrow,
            "inference table alias escapes",
        )
        sites.append(pc)
    require(sorted(sites) == sorted(permitted), "missing cache operation")
    inner = Graph(
        method(
            mir,
            "scope",
            "(_1: &mut InferredTypes, _2: &typing::Context) -> InferenceScope",
        )
    )
    for _, line in uses(inner, "_1"):
        require(
            re.fullmatch(
                r"_\d+ = (?:copy |&(?:mut )?)\(\(\*_1\)\.[012]: [^;]+\);", line
            )
            and line.count("_1)") == 1,
            "scope interner accesses the inference table",
        )


def check_extractor(s, mir):
    f = Graph(method(mir, "require_inferred", "(_1: JudgmentValue) -> Handle<Term>"))
    disc = only(
        (
            line.split()[0]
            for line in f.blocks[0]
            if line.endswith(" = discriminant(_1);")
        ),
        "inferred result discriminant",
    )
    require(
        f.blocks[0][-1].startswith(f"switchInt(move {disc})"), "wrong input judgment"
    )
    expected = str(s.variants["JudgmentValue"].index("Inferred"))
    for tag, dst in f.edges[0].items():
        returns = f.walk(
            dst, lambda pc: True if f.blocks[pc][-1] == "return;" else None
        )
        require(
            returns == ({True} if tag == expected else set()),
            "wrong result tag is accepted",
        )
    require(
        f.origin("_0") == f"((_1 as Inferred).0: {HANDLE})",
        "wrong inferred result payload",
    )


def check_key(s, mir, read):
    g = s.g
    probe = g.find("::required_bindings(")
    closed = g.find("<Option<u32> as PartialEq>::eq(")
    query = g.blocks[probe][-1]
    arena, subject = inputs(query)
    borrowed = only(
        (k for k, ds in g.defs.items() if ds == {"&" + s.current}), "current operation"
    )
    expected = f"(((*{borrowed}) as Infer).0: {HANDLE})"
    require(
        g.origin(arena) == "_1" and g.origin(subject) == expected,
        "closedness requested for another term",
    )
    eq = g.blocks[closed][-1]
    summary, constant = inputs(eq)
    require(
        g.origin(summary) == g.origin(query.split()[0]),
        "closedness ignores required bindings",
    )
    promoted = re.fullmatch(
        r"const typing::judgments::(drive_in_context::promoted\[\d+\])",
        g.origin(constant),
    )
    require(promoted is not None, "closedness lacks a promoted zero")
    literal = only(
        re.findall(
            "^const " + re.escape(promoted[1]) + r": &Option<u32> = \{.*?^\}",
            mir,
            re.MULTILINE | re.DOTALL,
        ),
        "closedness constant",
    )
    cg = Graph(literal)
    require(
        len(cg.blocks) == 1
        and cg.blocks[0][-1] == "return;"
        and cg.origin("_0") == "Option::<u32>::Some(const 0_u32)",
        "closedness requires Some(0)",
    )
    branch = g.edges[closed]["return"]
    require(
        g.blocks[branch][-1].startswith("switchInt(move " + eq.split()[0] + ")"),
        "closedness ignores equality",
    )
    start = s.arm(s.outer, "Operation", "Infer")
    for entry, required in ((start, probe), (g.edges[probe]["return"], closed)):
        require(
            g.walk(
                entry,
                lambda pc, required=required: (
                    "seen"
                    if pc == required
                    else "bypass"
                    if pc in {read, branch, s.op_switch, s.outer, s.pop}
                    else g.result_class(pc)
                ),
            )
            == {"seen"},
            "inference bypassed its closedness guard",
        )
    pool, _ = stored_pair(s, inputs(g.blocks[read][-1])[1])

    def selection(pc):
        if pc == read:
            return "get"
        opts = [line for line in g.blocks[pc] if line.startswith(pool + " = ")]
        if opts:
            return (
                "open"
                if opts[0].startswith(pool + " = InferredTypes::scope(")
                else "zero"
            )
        return g.result_class(pc)

    for edge, choice in (("0", "open"), ("otherwise", "zero")):
        require(
            g.walk(g.edges[branch][edge], selection) == {choice},
            "closed/open scope routes reversed",
        )
    for pc in g.normal:
        if selection(pc) in {"open", "zero"}:
            require(
                all(g.walk(dst, selection) == {"get"} for dst in g.targets(pc)),
                "scope changed before lookup",
            )
    require(
        g.origin(inputs(g.origin(inputs(g.blocks[read][-1])[1]))[1]) == expected,
        "cache lookup used another original handle",
    )
    return expected


def delivery(s, start):
    g = s.g
    # Follow all paths up to the next loop, tracking the actual assignment.
    work = [(start, None)]
    seen, found = set(), set()
    while work:
        pc, result = work.pop()
        if (pc, result) in seen:
            continue
        seen.add((pc, result))
        if pc == s.pop:
            require(result is not None, "missing returned handle")
            found.add(result)
            continue
        require(pc != s.outer and not g.result_class(pc), "cache delivery escaped")
        for line in g.blocks[pc]:
            if line.startswith(s.value + " = "):
                require(result is None, "duplicate returned handle")
                expr = line[len(s.value) + 3 : -1]
                rhs = re.fullmatch(
                    r"JudgmentValue::Inferred\((?:move|copy) (_\d+)\)", g.origin(expr)
                )
                require(rhs is not None, "cache delivered a different judgment")
                result = (pc, rhs[1])
        work.extend((dst, result) for dst in g.targets(pc))
    return only(found, "inferred handle return")


def wiring(s, mir):
    g = s.g
    read, write = g.find(TABLE + "get::"), g.find(TABLE + "insert(")
    check_aliases(s, mir, read, write)
    check_extractor(s, mir)
    subject = check_key(s, mir, read)
    lookup = g.blocks[read][-1].split()[0]
    branch = g.edges[read]["return"]
    disc = g.blocks[branch][-2].split()[0]
    require(
        g.blocks[branch][-1].startswith("switchInt(move " + disc + ")")
        and set(g.edges[branch]) == {"1", "otherwise"},
        "lookup ignored its Option",
    )
    hit = g.find(">::ReusedInference(move ")
    installed = only(
        (r for r in g.blocks[hit] if ">::ReusedInference(move " in r),
        "cache hit result",
    )
    require(
        g.origin(inputs(installed)[0]) == f"(({lookup} as Some).0: &{HANDLE})",
        "cache hit uses another lookup",
    )
    _, payload = delivery(s, s.arm(s.op_switch, "Operation", "ReusedInference"))
    cached = f"(({s.current} as ReusedInference).0: {HANDLE})"
    require(g.origin(payload) == cached, "cache hit loses its payload")
    insert = g.blocks[write][-1]
    _, key, stored = inputs(insert)
    key_term = inputs(g.origin(key))[1]
    captured = g.origin(key_term)
    popped = f"(({s.popped} as Some).0: typing::judgments::Pending<'_>)"
    pair = inputs(g.origin(key))
    require(
        [g.origin(x) for x in pair]
        == [
            f"(({popped} as RememberInference).0: typing::judgments::InferenceScope)",
            f"(({popped} as RememberInference).1: {HANDLE})",
        ],
        "write key uses another frame",
    )
    extraction = g.origin(stored)
    require(
        extraction.startswith("JudgmentValue::require_inferred(")
        and g.origin(only(inputs(extraction), "child judgment")) == s.value,
        "wrong physical child at insertion",
    )
    after, forwarded = delivery(s, g.edges[write]["return"])
    sources = {extraction: "result", captured: "subject"}
    require(g.origin(forwarded) in sources, "unknown forwarded handle")
    # A miss must capture the same raw request (not a similarly named field on a different object).
    remembers = [
        (pc, line)
        for pc in g.normal
        for line in g.blocks[pc]
        if ">::RememberInference {" in line
    ]
    _, capture = only(remembers, "remember frame")
    scope, original = inputs(capture)
    lookup_scope, lookup_term = inputs(g.origin(inputs(g.blocks[read][-1])[1]))
    require(
        g.origin(original) == subject == g.origin(lookup_term)
        and g.origin(scope) == g.origin(lookup_scope),
        "miss saved a different scope or subject",
    )
    for edge, event in (
        ("1", ("run", "ReusedInference")),
        ("otherwise", ("push", "RememberInference")),
    ):
        routes = s.segments(g.edges[branch][edge], {}, True)
        require(
            len(routes) == 1
            and all(len(path) == 1 and path[0][:2] == event for path in routes),
            "lookup outcome chose the wrong cache operation",
        )
    return ("result", "result", sources[g.origin(forwarded)]), (
        after,
        forwarded,
        key_term,
    )


def certificate(operands):
    text = (HERE / "CompiledHandles.lean.in").read_text(encoding="utf8")
    for name, operand in zip(("HIT", "STORE", "FORWARD"), operands, strict=True):
        text = text.replace("@" + name + "@", "." + operand)
    return text


def check_values(lean, out, s, body, typing, term, mir, run_lean, change_block):
    operands, (after, forwarded, term_temp) = wiring(s, mir)
    run_lean(
        lean,
        out,
        "InferredHandles",
        (HERE / "InferredHandles.lean").read_text(encoding="utf8"),
    )
    log = run_lean(lean, out, "CompiledHandles", certificate(operands))
    for name in (
        "returned_to_caller",
        "returned_handle",
        "all_entries",
        "sound_reuse",
        "decoded_reuse",
        "control_flow",
        "hit_path",
        "miss_path",
    ):
        audit = only(
            (
                line
                for line in log.splitlines()
                if "'" + "Omega.DriverFlow.Handles.Compiled." + name + "'" in line
            ),
            name,
        )
        allowed = {"[propext, Quot.sound]", "[propext]", "[]"}
        require(
            audit.split("depends on axioms: ")[-1] in allowed
            or "does not depend on any axioms" in audit,
            audit,
        )
    # Use the saved subject of this frame instead of its child. The return tag
    # and every graph edge stay intact. Locate the live original MIR local.
    target = s.g.origin(term_temp)
    subject = only(
        (k for k, defs in s.g.defs.items() if "copy " + target in defs),
        "saved inference subject",
    )
    raw = change_block(
        body,
        s,
        after,
        lambda block: re.sub(
            rf"({forwarded} = (?:copy|move) )_\d+;", rf"\g<1>{subject};", block
        ),
    )
    wrong = Schedule(Graph(raw), typing, term)
    changed, _ = wiring(wrong, mir)
    require(
        changed == ("result", "result", "subject"),
        "forwarded subject did not reach the caller",
    )
    run_lean(
        lean,
        out,
        "WrongInferredHandle",
        certificate(changed),
        "Tactic `decide` proved that the proposition",
    )
    guard = s.g.find("<Option<u32> as PartialEq>::eq(")
    branch = s.g.edges[guard]["return"]
    old = s.g.blocks[branch][-1]
    opened, closed = (s.g.edges[branch][label] for label in ("0", "otherwise"))
    flip = change_block(
        body,
        s,
        branch,
        lambda block: block.replace(
            old,
            old.replace(
                f"0: bb{opened}, otherwise: bb{closed}",
                f"0: bb{closed}, otherwise: bb{opened}",
            ),
        ),
    )
    try:
        wiring(Schedule(Graph(flip), typing, term), mir)
    except ValueError as error:
        require(str(error) == "closed/open scope routes reversed", str(error))
    else:
        raise ValueError("accepted reversed open and closed scope choices")
    return {
        "hit": operands[0],
        "write": operands[1],
        "returned_after_write": operands[2],
        "controls": [
            "wrong returned handle after a write",
            "reversed open/closed scope routes",
        ],
    }
