"""Interpret ordinary signature-control MIR with symbolic row, arena, prefix and cursor operands."""

import re
from dataclasses import dataclass, field

from soundness.driver_flow.mir import Graph, only


def function(mir, name):
    body = only(
        re.findall(
            r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.MULTILINE | re.DOTALL
        ),
        name,
    )
    return Graph(body)


def require(test, message):
    if not test:
        raise ValueError(message)


def strip_outer(expr):
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        for i, char in enumerate(expr):
            depth += (char == "(") - (char == ")")
            if depth == 0:
                break
        if i != len(expr) - 1:
            break
        expr = expr[1:-1]
    return expr


@dataclass
class State:
    env: dict
    has_row: bool = True
    body: bool = True
    sort_ok: bool = True
    check_ok: bool = True
    formed: bool = True
    calls: list = field(default_factory=list)
    closure_type: str = ""
    error_type: str = ""

    def value(self, expr):
        expr = strip_outer(expr.strip())
        if expr == "":
            return "unit"
        if re.fullmatch(r"_\d+", expr):
            if expr not in self.env:
                raise ValueError(f"Uninitialized MIR temporary {expr}")
            return self.env[expr]
        if expr.startswith("const "):
            literal = expr[6:]
            if literal in ("true", "false", "()"):
                return {"true": True, "false": False, "()": "unit"}[literal]
            return int(
                only(re.findall(r"^(\d+)_(?:usize|u32)$", literal), "integer literal")
            )
        for prefix in ("no_retag copy ", "copy ", "move ", "&mut ", "&", "*"):
            if expr.startswith(prefix):
                if prefix == "&mut " and re.fullmatch(r"_\d+", expr[len(prefix) :]):
                    return ("place", expr[len(prefix) :])
                return self.value(expr[len(prefix) :])
        if m := re.fullmatch(r"(.+) as (Some|Break|Continue)", expr):
            obj = self.value(m[1])
            require(obj[0] == m[2], "MIR selected an absent variant field")
            return ("payload", *obj[1:])
        if m := re.fullmatch(r"(.+)\.(\d+): (.+)", expr):
            obj = self.value(m[1])
            slot = int(m[2])
            if obj == "row":
                return (
                    "arity",
                    "type",
                    ("Some", "body") if self.body else ("None",),
                    ("Ordinary",),
                )[slot]
            if obj == "error-capture" and slot == 0:
                return "index"
            if obj == "capture":
                return ("arena", ("context", "arity", "prefix"), "row", "budget")[slot]
            if isinstance(obj, tuple) and obj[0] in (
                "payload",
                "checked-add",
                "Signature",
                "typing::Context",
                "signature::Declaration",
            ):
                return obj[1:][slot]
        if m := re.fullmatch(r"(.+)\[(_\d+)\]", expr):
            require(
                (self.value(m[1]), self.value(m[2])) == ("rows", "index"),
                "wrong declaration lookup",
            )
            return "row"
        raise ValueError(f"Unsupported ordinary MIR operand: {expr}")

    def call(self, name, args):
        if name == "infer_sort" or name == "check_type":
            inputs = ("arena", ("context", "arity", "prefix"))
            wanted = (
                inputs
                + (("type",) if name == "infer_sort" else ("body", "type"))
                + ("budget",)
            )
            require(args == wanted, f"{name} operands changed: {args}")
            self.calls.append("sort" if name == "infer_sort" else "body")
            success = self.sort_ok if name == "infer_sort" else self.check_ok
            return (
                ("Ok", "sort" if name == "infer_sort" else "unit")
                if success
                else ("Err", "error")
            )
        if name.endswith(" as Try>::branch"):
            tag, arg = args[0]
            require(tag in ("Ok", "Err"), "Try on a non-result")
            return ("Continue" if tag == "Ok" else "Break", arg)
        if name.endswith(">::from_residual"):
            return ("Err", args[0])
        if name.startswith("Result::<") and "::map_err::<" in name:
            result, mapper = args
            require(
                self.error_type in name and mapper == ("error-at", "index"),
                "wrong failure ordinal",
            )
            return ("Err", ("at", "index", result[1])) if result[0] == "Err" else result
        if name.startswith("Result::<") and name.endswith("::Ok"):
            return ("Ok", *args)
        if name.startswith("Result::<") and name.endswith("::Err"):
            return ("Err", *args)
        if name == "discriminant":
            return {"Continue": 0, "Break": 1, "Ordinary": 0, "None": 0, "Some": 1}[
                args[0][0]
            ]
        if (
            name == "PtrMetadata"
            or name == "core::slice::<impl [signature::Declaration]>::len"
        ):
            require(args == ("rows",), "wrong slice for declaration count")
            return "length"
        if name == "Lt":
            require(args == ("index", "length"), "wrong declaration loop limit")
            return self.has_row
        if name == "AddWithOverflow":
            require(args == ("index", 1), "wrong declaration increment")
            return ("checked-add", "next-index", False)
        if name == "typing::Context::with_level_arity":
            return ("empty-context", *args)
        if name == "typing::Context::with_signature":
            ctx, prefix = args
            require(
                ctx == ("empty-context", "arity"),
                "wrong declaration arity or base context",
            )
            return ("context", ctx[1], prefix)
        if name in (
            "<Signature as Clone>::clone",
            "<signature::Declaration as Clone>::clone",
        ):
            return args[0]
        if name == "Signature::push":
            place, item = args
            require(
                place == ("place", "_2") and item == "row",
                "appended a different declaration or signature",
            )
            self.env["_2"] = ("append", self.env["_2"], item)
            return "unit"
        if name.endswith(" as FnMut<()>>::call_mut"):
            place, unit = args
            require(
                self.closure_type in name
                and place[0] == "place"
                and unit == "unit"
                and self.env[place[1]]
                == (
                    "checker",
                    "arena",
                    ("context", "arity", "prefix"),
                    "row",
                    "budget",
                ),
                "wrong declaration check capture",
            )
            self.calls.append("formation")
            return ("Ok", "unit") if self.formed else ("Err", "error")
        if name == "Signature::new":
            return "empty"
        if name == "Signature::len":
            require(args == ("previous",), "wrong extension origin")
            return "previous-length"
        if name == "Signature::declarations":
            require(args == ("previous",), "wrong source of prefix rows")
            return "previous-rows"
        if name in (
            "std::slice::<impl [signature::Declaration]>::to_vec",
            "<Vec<signature::Declaration> as Deref>::deref",
        ):
            return args[0]
        if name == "Vec::<signature::Declaration>::extend_from_slice":
            place, added = args
            require(
                place[0] == "place"
                and self.env[place[1]] == "previous-rows"
                and added == "added",
                "wrong extension rows",
            )
            self.env[place[1]] = "previous-plus-added"
            return "unit"
        if name == "check_from":
            self.calls.append(args)
            return "delegated-result"
        raise ValueError(f"Unmodeled call in ordinary signature MIR: {name}")

    def assignment(self, rhs):
        if m := re.fullmatch(
            r"SignatureCheckError \{ declaration: (.*?), error: (.*?) \}", rhs
        ):
            return ("at", self.value(m[1]), self.value(m[2]))
        if rhs.startswith("{closure@"):
            fields = re.findall(r"(\w+): (?:move|copy) (_\d+)", rhs)
            if [name for name, _ in fields] == ["position"]:
                require(
                    rhs.startswith(self.error_type + " {"), "changed error callback"
                )
                return ("error-at", self.value(fields[0][1]))
            require(
                [name for name, _ in fields]
                == ["arena", "context", "declaration", "budget"],
                "unknown formation callback",
            )
            require(
                rhs.startswith(self.closure_type + " {"), "changed formation callback"
            )
            return ("checker", *(self.value(value) for _, value in fields))
        if rhs.endswith(")") and not rhs.startswith(
            ("(", "&", "const ", "copy ", "move ", "no_retag ")
        ):
            name, raw = rhs.rsplit("(", 1)
            # Discriminants can contain nested parenthesized places.
            if rhs.startswith("discriminant("):
                name, raw = "discriminant", rhs[len("discriminant(") :]
            operands = raw[:-1]
            args = (
                tuple(self.value(a) for a in operands.split(", ")) if operands else ()
            )
            return self.call(name, args)
        return self.value(rhs)


def execute(g, state, header=None):
    pc = 0
    seen = set()
    while pc not in seen:
        seen.add(pc)
        require(pc not in g.cleanup, "cleanup entered a normal return")
        for line in g.blocks[pc]:
            if line.startswith(("StorageLive(", "StorageDead(")) or line == "nop;":
                continue
            command = line.split(" -> ", 1)[0].removesuffix(";")
            if m := re.fullmatch(r"(_\d+) = (.*)", command):
                state.env[m[1]] = state.assignment(m[2])
            elif command.startswith("switchInt("):
                key = str(int(state.value(command[10:-1])))
                pc = g.edges[pc].get(key, g.edges[pc].get("otherwise"))
                require(pc is not None, "missing MIR switch edge")
                break
            elif command.startswith("assert("):
                operand = command[7:].split(", ", 1)[0]
                negated = operand.startswith("!")
                require(
                    bool(state.value(operand.removeprefix("!"))) != negated,
                    "failed MIR bounds or arithmetic assertion",
                )
            elif command == "return":
                return state.env["_0"]
            elif not (command == "goto" or re.fullmatch(r"drop\(_\d+\)", command)):
                raise ValueError(f"Unmodeled signature MIR statement: {command}")
        else:
            pc = only(g.targets(pc), "normal successor")
    require(header is not None and pc == header, "unexpected cycle in signature MIR")
    require(
        tuple(state.env[f"_{i}"] for i in range(1, 6))
        == ("arena", ("append", "prefix", "row"), "rows", "next-index", "budget"),
        "changed loop input or incomplete append and cursor update",
    )
    return "append"
