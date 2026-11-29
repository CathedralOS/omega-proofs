"""Bind ordinary fresh returns in the measured cache forest to their compiled Rust operands."""

import re

from soundness.driver_flow import binder_program, leaf_body
from soundness.driver_flow.head_program import region
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.driver_flow.schedule import Schedule, variants
from soundness.driver_flow.signature_mir import State, require
from soundness.ground.declarations import KERNEL
from soundness.typing import compiled_binders
from soundness.typing.compiled_leaf import (
    BindingLookup,
    arguments,
    binding_operands,
    call,
    function,
    scheduled_leaf,
)


class ReturnedLeaf(leaf_body.Leaf):
    """The newer driver passes a handle. Only its actual arena read supplies the row."""

    def __init__(self, tags, row, mode, mapper, by_handle):
        super().__init__(tags, row, mode, mapper)
        self.row = self.env["_3"]
        if by_handle:
            self.env["_3"] = "subject"

    def call(self, name, args):
        if name == "term::TermArena::node":
            require(args == ("arena", "subject"), "leaf read another physical handle")
            self.events.append(name)
            return self.row
        if name == "Vec::<term::Level>::is_empty":
            require(args == ("empty-levels",), "checked another vector for emptiness")
            self.events.append(name)
            return True
        return super().call(name, args)


def leaf_results(mir, schedule):
    graph = schedule.g
    leaf = Graph(function(mir, "infer_leaf_type"))
    mapper = Graph(function(mir, r"infer_leaf_type::\{closure#0\}"))
    rows = schedule.variants["Term"]
    by_handle = "_3: Handle<Term>" in leaf.header.splitlines()[0]
    site = call(graph, "infer_leaf_type")
    if by_handle:
        current = graph.binding("current")
        subject = f"(({current} as Infer).0: arena::Handle<term::Term>)"
        arena, ctx, term = arguments(graph, site)
        clone = re.fullmatch(r"<typing::Context as Clone>::clone\(move (_\d+)\)", ctx)
        require(
            arena == "_1"
            and term == subject
            and clone
            and graph.origin(clone[1]) == "_2",
            "scheduled leaf did not receive the current term, arena and context",
        )
        disc = only(
            (
                m
                for line in graph.blocks[schedule.term_switch]
                if (m := re.fullmatch(r"(_\d+) = discriminant\(\(\*(_\d+)\)\);", line))
            ),
            "borrowed input discriminant",
        )
        read = re.fullmatch(
            r"term::TermArena::node\(move (_\d+), move (_\d+)\)", graph.origin(disc[2])
        )
        require(
            read
            and (graph.origin(read[1]), graph.origin(read[2])) == ("_1", subject)
            and graph.blocks[schedule.term_switch][-1].startswith(
                f"switchInt(move {disc[1]})"
            ),
            "driver classified another physical row",
        )
    else:
        scheduled_leaf(graph)
    cases = graph.edges[schedule.term_switch]
    for tag in ("Variable", "Sort", "Constant"):
        require(
            cases.get(str(rows.index(tag)), cases["otherwise"]) == graph.find(site[0]),
            f"driver routed {tag} away from leaf inference",
        )

    # The leaf callback's successful value is the one delivered to pending frames.
    pc = graph.edges[graph.find(site[0])]["return"]
    branch = graph.blocks[pc][-1]
    result = branch.split(" = ")[0]
    require(
        f" as Try>::branch(move {site[1]})" in branch, "driver ignored leaf success"
    )
    pc = graph.edges[pc]["return"]
    require(
        f"discriminant({result})" in " ".join(graph.blocks[pc]),
        "wrong leaf result test",
    )
    failed = State({result: ("Break", "leaf-error")})
    require(
        region(graph, failed, graph.edges[pc]["1"], {}) == ("Err", "leaf-error"),
        "driver replaced the leaf inference error",
    )
    pc = graph.edges[pc]["0"]
    aliases = {f"(({result} as Continue).0: arena::Handle<term::Term>)"}
    delivered = []
    for line in graph.blocks[pc]:
        if match := re.fullmatch(r"(_\d+) = (?:copy|move) (.+);", line):
            if match[2] in aliases:
                aliases.add(match[1])
            else:
                aliases.discard(match[1])
        if match := re.fullmatch(
            r"(_\d+) = JudgmentValue::Inferred\(move (_\d+)\);", line
        ):
            delivered.append(match[2] in aliases)
    require(delivered == [True], "driver replaced the returned leaf handle")

    tags = {name: rows.index(name) for name in ("Variable", "Sort", "Constant")}
    for row, mode, expected in (
        ("Variable", "ok", ("Ok", "lifted")),
        (
            "Variable",
            "unbound",
            (
                "Err",
                ("UnboundVariable", (("index", "index"), ("context_depth", "depth"))),
            ),
        ),
        ("Sort", "ok", ("Ok", "allocated")),
        ("Sort", "overflow", ("Err", ("overflow",))),
        ("Constant", "ok", ("Ok", "declared-type" if by_handle else "instantiated")),
        (
            "Constant",
            "arity",
            (
                "Err",
                (
                    "DeclarationArityMismatch",
                    (
                        ("declaration", "ordinal"),
                        ("expected", "expected-arity"),
                        ("supplied", 0),
                    ),
                ),
            ),
        ),
    ):
        state = ReturnedLeaf(tags, row, mode, mapper, by_handle)
        require(region(leaf, state, 0, {}) == expected, f"wrong {row} {mode} return")
        required = ["term::TermArena::node"] if by_handle else []
        if row == "Variable":
            required += ["typing::Context::lookup", "typing::Context::len"]
        elif row == "Sort":
            required += [
                "typing::Context::level_arity",
                "Sort::level",
                "check_level",
                "Sort::level",
                "levels::<impl term::Level>::successor",
            ]
            if mode == "ok":
                required.append("term::TermArena::insert")
        else:
            required += [
                "typing::Context::signature",
                "Signature::get",
                "Vec::<term::Level>::len",
            ]
            if mode == "ok":
                required.append("<&Vec<term::Level> as IntoIterator>::into_iter")
                required += (
                    ["Vec::<term::Level>::is_empty"]
                    if by_handle
                    else ["<Vec<term::Level> as Deref>::deref", "instantiate_levels"]
                )
            else:
                required.append("Vec::<term::Level>::len")
        require(state.events == required, f"changed {row} {mode} primitive order")


class LiteralSuccessor(State):
    def value(self, expr):
        raw = leaf_body.strip_outer(expr)
        if match := re.fullmatch(r"(.+) as Constant", raw):
            require(self.value(match[1]) == "level", "successor read another level")
            return ("payload", "n")
        if raw == "term::Level::Constant":
            return "constructor"
        return super().value(expr)

    def call(self, name, args):
        if name == "discriminant" and args == ("level",):
            return self.literal_tag
        if name == "core::num::<impl u32>::checked_add":
            require(
                args == ("n", 1),
                "literal successor must add one with overflow checking",
            )
            return self.sum
        if name.startswith("Option::<u32>::map::<"):
            require(
                args == (self.sum, "constructor"), "wrong literal successor mapping"
            )
            return self.sum
        return super().call(name, args)


class PreparedType(State):
    def __init__(self, mir, remapping_tag):
        super().__init__({"_1": "arena", "_2": "declared-type", "_3": "empty"})
        self.remapping_tag = remapping_tag
        self.helpers = {
            "remap": Graph(function(mir, "remap")),
            "preserves": Graph(
                function(mir, r"substitution::<impl [^\n]+>::preserves")
            ),
        }
        require(
            re.search(
                r"::preserves::promoted\[0\]: &Option<bool> = \{[^}]+"
                r"(_\d+) = Option::<bool>::Some\(const false\);\s+_0 = &\1;\s+return;\s+\}\s+\}",
                mir,
            ),
            "parameter-free sentinel is not Some(false)",
        )
        self.steps = []

    def value(self, expr):
        if expr == "const substitution::Remapping::<'_>::preserves::promoted[0]":
            return ("Some", False)
        return super().value(expr)

    def assignment(self, rhs):
        if match := re.fullmatch(
            r"Remapping::<'_>::Levels \{ arguments: (move _\d+) \}", rhs
        ):
            require(
                self.value(match[1]) == "empty", "wrong declaration level arguments"
            )
            return "levels"
        return super().assignment(rhs)

    def call(self, name, args):
        if name == "discriminant" and args == ("levels",):
            return self.remapping_tag
        if name == "term::TermArena::has_level_params":
            require(
                args == ("arena", "declared-type"),
                "checked another type's prepared summary",
            )
            self.steps.append("summary")
            return ("Some", False)
        if name == "<Option<bool> as PartialEq>::eq":
            return args[0] == args[1]
        if name in ("remap", "Remapping::<'_>::preserves"):
            helper = name.split("::")[-1]
            expected = (
                ("arena", "declared-type", 0, "levels")
                if helper == "remap"
                else ("levels", "arena", "declared-type", 0)
            )
            require(args == expected, "changed declaration remap operands")
            previous = self.env
            self.env = {f"_{i}": val for i, val in enumerate(args, 1)}
            self.steps.append(helper)
            try:
                return region(self.helpers[helper], self, 0, {})
            finally:
                self.env = previous
        return super().call(name, args)


class SignatureLookup(State):
    """Execute Signature::get up to the bounds-checked Rust slice operation."""

    def call(self, name, args):
        if name in (
            "<Rc<Vec<signature::Declaration>> as Deref>::deref",
            "<Vec<signature::Declaration> as Deref>::deref",
        ):
            require(args == ("declarations",), "lookup read another signature table")
            return "declarations"
        if name == "<usize as TryFrom<u32>>::try_from":
            require(
                args == ("ordinal",), "declaration lookup converted a different ordinal"
            )
            return ("Ok", "index")
        if name == "Result::<usize, TryFromIntError>::ok":
            require(args == (("Ok", "index"),), "lost declaration index")
            return ("Some", "index")
        if name == "<Option<usize> as Try>::branch":
            require(args == (("Some", "index"),), "wrong checked declaration index")
            return ("Continue", "index")
        if name == "core::slice::<impl [signature::Declaration]>::get::<usize>":
            require(args == ("declarations", "index"), "indexed another signature row")
            return self.indexed
        return super().call(name, args)


def declaration_lookup(mir):
    sig = ("Signature", "declarations", "constructors", "recursors")
    ctx = ("typing::Context", "bindings", "arity", sig)
    getter = Graph(function(mir, r"typing::<impl [^\n]+>::signature"))
    require(
        region(getter, State({"_1": ctx}), 0, {}) == sig,
        "read another context signature",
    )
    get = Graph(function(mir, r"signature::<impl [^\n]+>::get"))
    for result in (("Some", "row-at-index"), ("None",)):
        state = SignatureLookup({"_1": sig, "_2": "ordinal"})
        state.indexed = result
        require(
            region(get, state, 0, {}) == result,
            "lookup replaced the indexed declaration",
        )


def extract(mir, typing, term, subst):
    schedule = Schedule(Graph(driver_body(mir)), typing, term)
    declaration_lookup(mir)
    lookup = Graph(function(mir, r"typing::<impl [^\n]+>::lookup"))
    position = Graph(function(mir, "binding_position"))
    require(
        binding_operands(lookup, position) == ("1", "distance"),
        "variable shift needs the checked index plus one",
    )
    length = Graph(function(mir, r"typing::<impl [^\n]+>::len"))
    state = BindingLookup(position, None)
    require(
        region(length, state, 0, {}) == "depth" and state.steps == ["length"],
        "unbound variable reported a different context depth",
    )
    leaf_results(mir, schedule)
    succ = Graph(function(mir, r"levels::<impl [^\n]+>::successor"))
    for result in (("Some", "n+1"), ("None",)):
        state = LiteralSuccessor({"_1": "level"})
        state.literal_tag = variants(
            term.replace("pub enum Level", "enum Level"), "Level"
        ).index("Constant")
        state.sum = result
        require(region(succ, state, 0, {}) == result, "wrong checked literal successor")

    enum = only(
        re.findall(r"enum Remapping<'a> \{\n(.*?)^\}", subst, re.DOTALL | re.MULTILINE),
        "remapping kinds",
    )
    kinds = [
        re.fullmatch(r"    (\w+) \{ [^{}=]+ \},", line) for line in enum.splitlines()
    ]
    require(all(kinds), "review remapping discriminants")
    prepared = PreparedType(mir, [kind[1] for kind in kinds].index("Levels"))
    inst = Graph(function(mir, "instantiate_levels"))
    require(
        region(inst, prepared, 0, {}) == ("Ok", "declared-type")
        and prepared.steps == ["remap", "preserves", "summary"],
        "empty instantiation did not return the parameter-free declaration type",
    )

    instructions = binder_program.instructions(mir, typing, term)["Pi"]
    require(
        instructions
        == [
            "inferDomain",
            "sortDomain",
            "save",
            "bind",
            "inferBody",
            "sortBody",
            "truncate",
            "insertSort",
            "deliver",
        ],
        "Pi changed the order of its child or allocation operations",
    )
    # Includes the literal weak-head route, codomain modality, both actual
    # literal operands to u32::max, result allocation, and mutation controls.
    compiled_binders.check(mir, typing, term, schedule)


def check(mir, compiler):
    kernel = compiler / KERNEL
    typing, term, subst = (
        (kernel / f).read_text(encoding="utf8")
        for f in ("typing.rs", "term.rs", "substitution.rs")
    )
    extract(mir, typing, term, subst)
    controls(mir, typing, term, subst)


def controls(mir, typing, term, subst):
    # These changes preserve the MIR call's type and the scheduler's frame tags.
    succ = function(mir, r"levels::<impl [^\n]+>::successor")
    add = call(Graph(succ), r"core::num::<impl u32>::checked_add")[0]
    leaf = function(mir, "infer_leaf_type")
    lookup = call(Graph(leaf), "Signature::get")[0]
    wrong_lookup = re.sub(r", move _\d+\)( -> )", r", const 0_u32)\1", lookup)
    variable = call(Graph(leaf), "typing::Context::lookup")[0]
    wrong_variable = re.sub(r", move _\d+\)( -> )", r", const 0_u32)\1", variable)
    context = function(mir, r"typing::<impl [^\n]+>::lookup")
    shift = call(Graph(context), "shift")[0]
    wrong_distance = re.sub(r", move _\d+\)( -> )", r", const 0_u32)\1", shift)
    position = function(mir, "binding_position")
    subtract = call(Graph(position), r"core::num::<impl usize>::checked_sub")[0]
    wrong_offset = re.sub(r", move _\d+\)( -> )", r", const 0_usize)\1", subtract)
    for body, old, new, diagnostic in (
        (
            succ,
            add,
            add.replace("const 1_u32", "const 0_u32"),
            "literal successor must add one",
        ),
        (leaf, lookup, wrong_lookup, "Signature::get operands changed"),
        (leaf, variable, wrong_variable, "typing::Context::lookup operands changed"),
        (
            context,
            shift,
            wrong_distance,
            "variable shift needs the checked index plus one",
        ),
        (position, subtract, wrong_offset, "variable subtract operands changed"),
    ):
        require(
            old != new and body.count(old) == 1 and mir.count(body) == 1,
            "absent return-rule control",
        )
        try:
            extract(mir.replace(body, body.replace(old, new)), typing, term, subst)
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError(f"accepted a changed fresh return: {diagnostic}")
