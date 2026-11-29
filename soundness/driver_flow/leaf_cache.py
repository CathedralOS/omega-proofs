"""Read the full inference-cache hit, leaf miss and failure paths from compiled Rust."""

import re
from itertools import product
from pathlib import Path

from soundness.driver_flow import leaf_body
from soundness.driver_flow.head_program import region
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.driver_flow.schedule import variants
from soundness.driver_flow.signature_mir import State, require, strip_outer
from soundness.ground.declarations import KERNEL
from soundness.levels.check_rust import replace_once
from soundness.strengthening.grant_consistency_check import check_module
from soundness.typing.compiled_leaf import analyze as physical_operands
from soundness.typing.compiled_leaf import call, function


class CacheState(State):
    def __init__(self, tags, row, bound, hit, ok):
        super().__init__(
            {
                "_1": "arena",
                "_2": "ambient",
                "_3": ("Infer", "subject"),
                "_4": "budget",
                "_5": "cache",
            }
        )
        self.tags = tags
        self.row = row
        self.bound = bound
        self.hit = hit
        self.ok = ok
        self.stack = []
        self.stored = []

    def value(self, expr):
        raw = strip_outer(expr)
        if raw == "const typing::judgments::drive_in_context::promoted[0]":
            return ("Some", 0)
        if m := re.fullmatch(r"(.+) as (Infer|ReusedInference|RememberInference)", raw):
            obj = self.value(m[1])
            require(obj[0] == m[2], "read a field from the wrong operation or frame")
            return ("payload", *obj[1:])
        if m := re.fullmatch(r"(.+)\.3: std::collections::HashMap<.+>", raw):
            require(self.value(m[1]) == "cache", "different inference cache")
            return "table"
        return super().value(expr)

    def drop_place(self, place):
        if re.fullmatch(r"_\d+", place):
            return
        require(
            self.value(place)[0] == "RememberInference",
            "unexpected projected pending destructor",
        )

    def assignment(self, rhs):
        if m := re.fullmatch(
            r"judgments::Pending::<'_>::RememberInference \{ scope: (.+), term: (.+) \}",
            rhs,
        ):
            return ("RememberInference", self.value(m[1]), self.value(m[2]))
        if m := re.fullmatch(r"\((move _\d+), (move _\d+)\)", rhs):
            return tuple(self.value(s) for s in m.groups())
        return super().assignment(rhs)

    def call(self, name, args):
        def event(tag, expected, value):
            require(args == expected, f"{tag} operands changed to {args}")
            self.calls.append(tag)
            return value

        if name == "<typing::Context as Clone>::clone":
            return event("clone", ("ambient",), "context")
        if name == "Vec::<judgments::Pending<'_>>::new":
            return event("stack", (), "stack")
        if name == "term::TermArena::required_bindings":
            return event("required", ("arena", "subject"), self.bound)
        if name == "<Option<u32> as PartialEq>::eq":
            return args[0] == args[1]
        if name == "InferenceScope":
            return args[0]
        if name == "InferredTypes::scope":
            return event("scope", ("cache", "context"), "local")
        if name.startswith("HashMap::<") and ">::get::<" in name:
            self.calls.append(("lookup", *args))
            return ("Some", "cached") if self.hit else ("None",)
        if name.startswith("HashMap::<") and name.endswith(">::insert"):
            self.stored.append(args)
            self.calls.append(("store", *args))
            return ("None",)
        if name == "Vec::<judgments::Pending<'_>>::push":
            place, frame = args
            require(self.env[place[1]] == "stack", "different pending stack")
            self.stack.append(frame)
            self.calls.append(("push", frame))
            return "unit"
        if name == "Vec::<judgments::Pending<'_>>::pop":
            require(self.env[args[0][1]] == "stack", "different returned stack")
            self.calls.append("pop")
            return ("Some", self.stack.pop()) if self.stack else ("None",)
        if name == "term::TermArena::get":
            return event("read", ("arena", "subject"), (self.row,))
        if name == "infer_leaf_type":
            return event(
                "infer",
                ("arena", "context", (self.row,)),
                ("Ok", "inferred") if self.ok else ("Err", "failure"),
            )
        if name == "Operation::<'_>::ReusedInference":
            return ("ReusedInference", *args)
        if name == "JudgmentValue::Inferred":
            return ("judgment", *args)
        if name == "JudgmentValue::require_inferred":
            require(args[0][0] == "judgment", "expected an inferred child")
            return args[0][1]
        if name == "discriminant" and args[0][0] in self.tags:
            return self.tags[args[0][0]]
        return super().call(name, args)


def extract(mir, typing, term):
    tag = {}
    for enum, src in (
        ("Operation", typing),
        ("Pending", typing),
        ("Term", term.replace("pub enum Term", "enum Term")),
    ):
        for i, variant in enumerate(variants(src, enum)):
            if variant in {
                "Infer",
                "RememberInference",
                "ReusedInference",
                "Sort",
                "Variable",
                "Constant",
            }:
                tag[variant] = i
    require(
        re.search(
            r"const drive_in_context::promoted\[0\]: &Option<u32> = \{[^}]+"
            r"(_\d+) = Option::<u32>::Some\(const 0_u32\);\s+_0 = &\1;\s+return;\s+\}\s+\}",
            mir,
        ),
        "closed-scope sentinel is not Some(0)",
    )
    graph = Graph(driver_body(mir))
    pop = call(graph, r"Vec::<judgments::Pending<'_>>::pop")
    resume = only(
        (pc for pc in graph.normal if pop[0] in graph.blocks[pc]), "pending pop"
    )
    records = []
    for row, bound, hit, ok in product(
        ("Sort", "Variable", "Constant"),
        (("None",), ("Some", 0), ("Some", "positive")),
        (False, True),
        (False, True),
    ):
        state = CacheState(tag, row, bound, hit, ok)
        ret = region(graph, state, 0, {resume: "resume"})
        for _ in range(2):
            if ret != "resume":
                break
            ret = region(graph, state, resume, {resume: "resume"})
        require(
            ret != "resume" and (not state.stack or ret[0] == "Err"),
            "unfinished leaf return",
        )
        records.append((row, bound, hit, ok, state.calls, state.stored, ret))
    return records, tag


def module(mir, typing, term):
    records, tags = extract(mir, typing, term)
    body = leaf_body.analyze(mir, tags)
    shapes = {}

    def bind(label, text):
        require(
            shapes.setdefault(label, text) == text,
            f"{label} depends on an unrelated outcome",
        )

    for row, bound, hit, ok, calls, stored, ret in records:
        start = ["clone", "stack", "required"]
        scoped = calls[len(start)] == "scope"
        if scoped:
            start.append("scope")
        key = ("local" if scoped else 0, "subject")
        start.append(("lookup", "table", key))
        bind(
            {
                ("None",): "UNKNOWN_SCOPE",
                ("Some", 0): "CLOSED_SCOPE",
                ("Some", "positive"): "OPEN_SCOPE",
            }[bound],
            "ops.scope hs s" if scoped else "(0,s)",
        )
        if hit:
            require(
                calls == [*start, "pop"]
                and not stored
                and ret[:1] == ("Ok",)
                and ret[1][0] == "judgment",
                "hit changed effects or result kind",
            )
            bind("HIT", {"cached": "cached", "subject": "subject"}[ret[1][1]])
        else:
            start += [("push", ("RememberInference", *key)), "read", "infer"]
            if not ok:
                require(
                    calls == start and not stored and ret == ("Err", "failure"),
                    "refused miss changed the table or error",
                )
                continue
            require(
                len(stored) == 1
                and calls == [*start, "pop", ("store", *stored[0]), "pop"]
                and ret[0] == "Ok"
                and ret[1][0] == "judgment",
                "successful miss changed callback order",
            )
            table, (scope, subject), value = stored[0]
            require(table == "table" and scope == key[0], "miss wrote in another scope")
            operands = {"subject": "subject", "inferred": "child"}
            for label, token in (
                ("STORE_KEY", subject),
                ("STORE_VALUE", value),
                ("RETURN", ret[1][1]),
            ):
                bind(label, operands[token])

    # Check the primitive calls as well as the observed result. In particular a
    # refused lookup, overflow or bad arity must never perform a later allocation.
    var = ["typing::Context::lookup", "typing::Context::len"]
    sort = [
        "typing::Context::level_arity",
        "Sort::level",
        "check_level",
        "Sort::level",
        "levels::<impl term::Level>::successor",
    ]
    name = ["typing::Context::signature", "Signature::get"]
    argc = "Vec::<term::Level>::len"
    inst = [
        *name,
        argc,
        "<&Vec<term::Level> as IntoIterator>::into_iter",
        "<Vec<term::Level> as Deref>::deref",
        "instantiate_levels",
    ]
    for row, mode, calls in (
        ("Variable", "ok", var),
        ("Variable", "unbound", var),
        ("Sort", "ok", [*sort, "term::TermArena::insert"]),
        ("Sort", "overflow", sort),
        ("Constant", "ok", inst),
        ("Constant", "parameter", inst),
        ("Constant", "unknown", [*name, "Signature::len"]),
        ("Constant", "arity", [*name, argc, argc]),
    ):
        require(
            body[row, mode][1] == calls, f"{row} {mode} changed its primitive effects"
        )
    for row, label, expected in (
        ("Variable", "VAR_OK", "lifted"),
        ("Sort", "SORT_OK", "allocated"),
        ("Constant", "NAME_OK", "instantiated"),
    ):
        value = body[row, "ok"][0]
        require(
            value == ("Ok", expected),
            f"{row} did not return its actual primitive result",
        )
        bind(label, value[1])
    for row, mode, label, error, fields, expr in (
        (
            "Variable",
            "unbound",
            "VAR_ERR",
            "UnboundVariable",
            (("index", "index"), ("context_depth", "depth")),
            "(.unbound i hs.length)",
        ),
        (
            "Constant",
            "arity",
            "ARITY",
            "DeclarationArityMismatch",
            (
                ("declaration", "ordinal"),
                ("expected", "expected-arity"),
                ("supplied", 0),
            ),
            "(.arity i e.levelArity 0)",
        ),
        (
            "Constant",
            "unknown",
            "MISSING",
            "UnknownDeclaration",
            (("declaration", "ordinal"), ("signature_len", "signature-length")),
            "(.unknown i pre.length)",
        ),
        (
            "Constant",
            "parameter",
            "PARAM",
            "UnboundLevelParameter",
            (("index", "parameter"), ("arity", 0)),
            "(.parameter p 0)",
        ),
    ):
        require(
            body[row, mode][0] == ("Err", (error, fields)),
            f"{row} changed its {mode} diagnostic",
        )
        bind(label, expr)
    require(
        body["Sort", "overflow"][0] == ("Err", ("overflow",)),
        "successor overflow was lost",
    )
    bind("SORT_ERR", ".overflow")
    distance, offset, successor, ordinal = physical_operands(mir, typing, term)[
        "physical_operands"
    ]
    require(
        offset == "distance" and ordinal == "*declaration",
        "unrepresented leaf selection",
    )
    bind("INDEX_STEP", str(distance))
    bind("SORT_STEP", str(successor))
    source = (
        Path(__file__).with_name("LeafCacheProgram.lean.in").read_text(encoding="utf8")
    )
    require(
        set(re.findall("@([A-Z_]+)@", source)) == shapes.keys(),
        "incomplete cache projection",
    )
    for label, value in shapes.items():
        source = source.replace("@" + label + "@", value)
    return source


def wrong_store(mir):
    driver = driver_body(mir)
    graph = Graph(driver)
    insert = call(
        graph, r"HashMap::<\(InferenceScope, Handle<Term>\), Handle<Term>>::insert"
    )
    lines = graph.blocks[graph.find(insert[0])]
    _, key, value = (arg.removeprefix("move ") for arg in insert[2].split(", "))
    pair = only(
        (
            m
            for line in lines
            if (m := re.fullmatch(key + r" = \(move _\d+, move (_\d+)\);", line))
        ),
        "cache key operands",
    )

    def copied(register):
        return only(
            (
                m
                for line in lines
                if (m := re.fullmatch(register + r" = copy (_\d+);", line))
            ),
            "copied cache operand",
        )

    original = copied(value)
    changed = replace_once(driver, original[0], f"{value} = copy {copied(pair[1])[1]};")
    return replace_once(mir, driver, changed)


def check(run, compiler, directory, mir):
    kernel = compiler / KERNEL
    typing = (kernel / "typing.rs").read_text(encoding="utf8")
    term = (kernel / "term.rs").read_text(encoding="utf8")
    source = module(mir, typing, term)
    status, report = run("LeafCacheProgram", source)
    if status or "sorryAx" in report:
        raise RuntimeError(report)
    namespace = "Omega.Strengthening.Runtime.LeafCache."
    usual = ("propext", "Classical.choice", "Quot.sound")
    reports = {
        namespace + name: usual
        for name in ("checked", "selected_key", "miss_observed", "compute_observed")
    }
    reports[namespace + "execution"] = ("propext", "Quot.sound")
    proof = check_module(run, "LeafCacheExecution", reports, directory)

    # Both operands are live term handles at Rust's insert. Substituting the
    # subject must change only the inserted value and break the execution theorem.
    wrong = module(wrong_store(mir), typing, term)
    require(
        wrong
        == replace_once(
            source,
            "put table (scope,subject) child",
            "put table (scope,subject) subject",
        ),
        "compiled wrong-store control did not reach the cache",
    )
    altered = replace_once(
        proof,
        "import LeafCacheProgram\nimport OrdinaryInference",
        "import OrdinaryInference\n" + wrong,
    )
    lines = altered.splitlines()
    first = next(
        i for i, line in enumerate(lines, 1) if line.startswith("theorem execution ")
    )
    last = next(
        i
        for i, line in enumerate(lines, 1)
        if i > first and line.startswith("structure PrimitiveReads ")
    )
    status, report = run("WrongLeafStore", altered)
    if not status or not any(f".lean:{i}:" in report for i in range(first, last)):
        raise RuntimeError(
            "Expected wrong physical store to fail in execution:\n" + report
        )

    mapper = function(mir, r"infer_leaf_type::\{closure#0\}")
    fields = only(
        re.finditer(r"index: (move _\d+), arity: (move _\d+)", mapper),
        "parameter error fields",
    )
    swapped = replace_once(mapper, fields[0], f"index: {fields[2]}, arity: {fields[1]}")
    try:
        module(replace_once(mir, mapper, swapped), typing, term)
    except ValueError as err:
        if "Constant changed its parameter diagnostic" not in str(err):
            raise
    else:
        raise RuntimeError(
            "Accepted transposed fields in the failed level instantiation"
        )
