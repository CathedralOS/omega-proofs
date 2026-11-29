"""Execute infer_leaf_type's ordinary paths with distinct primitive results."""

import re

from soundness.driver_flow.head_program import region
from soundness.driver_flow.mir import Graph
from soundness.driver_flow.signature_mir import State, require, strip_outer
from soundness.typing.compiled_leaf import function


class Leaf(State):
    def __init__(self, tags, row, mode, mapper):
        nodes = {
            "Variable": ("Variable", "index"),
            "Sort": ("Sort", "literal"),
            "Constant": ("Constant", "ordinal", "empty-levels"),
        }
        super().__init__({"_1": "arena", "_2": "context", "_3": nodes[row]})
        self.tags = tags
        self.mode = mode
        self.mapper = mapper
        self.entry = (
            "signature::Declaration",
            "expected-arity" if mode == "arity" else 0,
            "declared-type",
            "body",
        )
        self.events = []

    def value(self, expr):
        raw = strip_outer(expr)
        if m := re.fullmatch(r"(.+) as (Variable|Constant|Sort)", raw):
            obj = self.value(m[1])
            require(obj[0] == m[2], "leaf read the wrong term variant")
            return ("payload", *obj[1:])
        if m := re.fullmatch(r"(move _\d+) as usize \(IntToInt\)", raw):
            return self.value(m[1])
        if raw == "CoreError::LevelOverflow":
            return ("overflow",)
        return super().value(expr)

    def assignment(self, rhs):
        if rhs.startswith("CoreError::") and " { " in rhs:
            name, fields = rhs.removesuffix(" }").split(" { ")
            return (
                name.removeprefix("CoreError::"),
                tuple(
                    (k, self.value(v))
                    for k, v in (field.split(": ", 1) for field in fields.split(", "))
                ),
            )
        if rhs.startswith("{closure@"):
            match = re.fullmatch(
                r"\{closure@[^}]+\} \{ declaration: (move _\d+) \}", rhs
            )
            require(match, "unexpected leaf error closure")
            return ("payload", self.value(match[1]))
        return super().assignment(rhs)

    def call(self, name, args):
        def primitive(wanted, result):
            require(args == wanted, f"{name} operands changed: {args}")
            self.events.append(name)
            return result

        if name == "discriminant" and args[0][0] in self.tags:
            return self.tags[args[0][0]]
        if name == "typing::Context::lookup":
            return primitive(
                ("context", "arena", "index"),
                ("None",) if self.mode == "unbound" else ("Some", "lifted"),
            )
        if name == "typing::Context::len":
            return primitive(("context",), "depth")
        if name == "typing::Context::level_arity":
            return primitive(("context",), "arity")
        if name == "Sort::level":
            return primitive(("literal",), "level")
        if name == "check_level":
            return primitive(("arity", "level"), ("Ok", "unit"))
        if name.endswith("::successor"):
            return primitive(
                ("level",), ("None",) if self.mode == "overflow" else ("Some", "next")
            )
        if name.startswith("Option::<") and "::ok_or::<" in name:
            option, error = args
            return ("Ok", option[1]) if option[0] == "Some" else ("Err", error)
        if name == "Sort::Type":
            return ("type", *args)
        if name == "Term::Sort":
            return ("universe", *args)
        if name == "term::TermArena::insert":
            return primitive(("arena", ("universe", ("type", "next"))), "allocated")
        if name == "typing::Context::signature":
            return primitive(("context",), "prefix")
        if name == "Signature::get":
            return primitive(
                ("prefix", "ordinal"),
                ("None",) if self.mode == "unknown" else ("Some", self.entry),
            )
        if name == "Signature::len":
            return primitive(("prefix",), "signature-length")
        if name == "Vec::<term::Level>::len":
            return primitive(("empty-levels",), 0)
        if name == "Ne":
            return args[0] != args[1]
        if name.endswith(" as IntoIterator>::into_iter"):
            return primitive(("empty-levels",), "empty-iterator")
        if name.endswith(" as Iterator>::next"):
            (iterator,) = args
            require(
                iterator[0] == "place" and self.env[iterator[1]] == "empty-iterator",
                "changed universe iteration",
            )
            return ("None",)
        if name == "<Vec<term::Level> as Deref>::deref":
            return primitive(("empty-levels",), "empty-slice")
        if name == "instantiate_levels":
            return primitive(
                ("arena", "declared-type", "empty-slice"),
                ("Err", "parameter")
                if self.mode == "parameter"
                else ("Ok", "instantiated"),
            )
        if name.startswith("Result::<") and "::map_err::<" in name:
            value, closure = args
            if value[0] == "Ok":
                return value
            saved = self.env
            self.env = {"_1": closure, "_2": value[1]}
            try:
                return ("Err", region(self.mapper, self, 0, {}))
            finally:
                self.env = saved
        return super().call(name, args)


def analyze(mir, tags):
    graph = Graph(function(mir, "infer_leaf_type"))
    mapper = Graph(function(mir, r"infer_leaf_type::\{closure#0\}"))
    records = {}
    for row, modes in (
        ("Variable", ("ok", "unbound")),
        ("Sort", ("ok", "overflow")),
        ("Constant", ("ok", "unknown", "arity", "parameter")),
    ):
        for mode in modes:
            state = Leaf(tags, row, mode, mapper)
            records[row, mode] = (region(graph, state, 0, {}), state.events)
    return records
