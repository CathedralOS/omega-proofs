"""Enumerate all normal MIR paths from dispatch or resumption to the next loop."""

import re

from soundness.driver_flow.mir import only


def variants(src, name):
    enum = only(
        re.finditer(rf"(?m)^(\s*)\benum {name}(?:<'a>)? \{{\n(.*?)^\1\}}", src, re.S),
        name,
    )
    # Rust gives these enums consecutive discriminants in declaration order.
    # Refuse explicit discriminants or conditional variants before routing a
    # compiled switch by one of those numbers.
    if "=" in enum[2] or "#[" in enum[2].replace("#[default]", ""):
        raise ValueError(f"Review discriminants or conditional variants of {name}")
    tags = []
    indent = enum[1] + "    "
    for line in enum[2].splitlines():
        if not line.startswith(indent):
            continue
        text = line[len(indent) :]
        if not text or text.startswith((" ", "//", "},", "#[default]")):
            continue
        tag = re.fullmatch(r"(\w+)(?:,|\s*\{|\([^)]*\),)", text)
        if tag is None:
            raise ValueError(f"Review enum variant in {name}: {text}")
        tags.append(tag[1])
    return tags


class Schedule:
    def __init__(self, graph, typing, term):
        self.g = graph
        self.typing = typing
        self.variants = {
            n: variants(typing, n)
            for n in ("Operation", "Pending", "Compared", "JudgmentValue")
        }
        self.variants["Term"] = variants(
            term.replace("pub enum Term", "enum Term"), "Term"
        )
        self.pending = graph.binding("pending")
        self.current = graph.binding("current")
        self.frame = graph.binding("frame")
        self.pop = graph.find(">>::pop(")
        end = graph.blocks[self.pop][-1]
        self.popped = end.split(" = ")[0]
        self.option_switch = graph.edges[self.pop]["return"]
        self.frame_switch = graph.edges[self.option_switch]["1"]

        def switch(place, minimum):
            return only(
                (
                    pc
                    for pc in graph.normal
                    if len(graph.edges[pc]) >= minimum
                    and any(
                        f"discriminant({place})" in line for line in graph.blocks[pc]
                    )
                ),
                place,
            )

        self.inner_switch = switch(self.frame, 20)
        self.op_switch = switch(self.current, 7)
        self.outer = graph.find(
            "discriminant((*"
            + only(
                (
                    dst
                    for dst, defs in graph.defs.items()
                    if defs == {"&" + self.current}
                ),
                "borrow of current operation",
            )
            + "))"
        )
        self.value = only(
            re.findall(r"^\s*debug value => (_\d+);", graph.header, re.M)[:1],
            "delivered value",
        )
        self.context = only(
            re.findall(r"^\s*debug context => (_\d+);", graph.header, re.M)[1:],
            "cloned context",
        )
        self.binding_place = (
            f"({self.context}.0: std::vec::Vec<arena::Handle<term::Term>>)"
        )
        self.term_switch = only(
            (
                pc
                for pc in graph.normal
                if len(graph.edges[pc]) >= 16
                and self.operand_enum(pc) == "Term"
            ),
            "inference term switch",
        )
        self.term_node = self.switched_term(self.term_switch)
        expected = f"(({self.current} as Infer).0: arena::Handle<term::Term>)"
        if graph.origin(self.term_node[2]) != expected:
            raise ValueError("inference inspected a different source term")
        self.compared_switch = only(
            (pc for pc in graph.normal if self.operand_enum(pc) == "Compared"),
            "comparison result switch",
        )
        self.inferred = only(
            (
                slot
                for slot, defs in graph.defs.items()
                if len(defs) > 1
                and any(
                    value.startswith("JudgmentValue::require_inferred(")
                    for value in defs
                )
            ),
            "inference result resumed by the shared frame match",
        )
        self.events = {pc: self.block_events(pc) for pc in graph.normal}

    def switched_term(self, pc):
        lines = self.g.blocks[pc]
        switch = re.match(r"switchInt\((?:move|copy) (_\d+)\)", lines[-1])
        if not switch:
            return None
        for line in lines:
            match = re.fullmatch(rf"{switch[1]} = discriminant\((?:(_\d+)|\(\*(_\d+)\))\);", line)
            if match:
                place = match[1] or match[2]
                getter = "get" if match[1] else "node"
                call = re.fullmatch(rf"term::TermArena::{getter}\(move (_\d+), move (_\d+)\)", self.g.origin(place))
                if call and self.g.origin(call[1]) == "_1":
                    return place, getter, call[2]
        return None

    def operand_enum(self, pc):
        lines = self.g.blocks[pc]
        if not lines[-1].startswith("switchInt"):
            return None
        if self.switched_term(pc):
            return "Term"
        for line in lines:
            m = re.fullmatch(r"_\d+ = discriminant\((_\d+)\);", line)
            if m is not None:
                o = self.g.origin(m[1])
                if o.endswith(" as Compared).0: typing::judgments::Compared)"):
                    return "Compared"
        return None

    def arm(self, pc, enum, variant):
        i = self.variants[enum].index(variant)
        edges = self.g.edges[pc]
        return edges.get(str(i), edges["otherwise"])

    def field(self, arg):
        expr = self.g.origin(arg)
        if m := re.search(r" as (\w+)\)\.(\d+): ", expr):
            # Nested projections such as Option::Some(Pending::CheckScope).
            fields = re.findall(r" as (\w+)\)\.(\d+): ", expr)
            return ".".join(fields[-1])
        if expr.startswith("Vec::<Handle<Term>>::len("):
            self.check_bindings(expr)
            return expr
        if m := re.match(
            r"(Compared::\w+|Query::<'_>::ordinary|comparison::Work::<'_>::SharedSort)\b",
            expr,
        ):
            fields = [self.field(a) for a in re.findall(r"(?:move|copy) (_\d+)", expr)]
            return m[1].replace("::<'_>", "") + "(" + ",".join(fields) + ")"
        if expr.startswith("JudgmentValue::require_inferred("):
            return "inferred"
        return expr

    def check_bindings(self, expr):
        arg = re.search(r"\((?:move |copy )?(_\d+)[,)]", expr)[1]
        if self.g.origin(arg) != self.binding_place:
            raise ValueError(
                f"Expected cloned binding vector, got {self.g.origin(arg)}"
            )

    def block_events(self, pc):
        events = []
        for line in self.g.blocks[pc]:
            if (
                line.startswith(self.inferred + " = ")
                and "::require_inferred(" not in line
            ):
                events.append(("rewrite_inferred",))
            if m := re.search(
                r"Vec::<judgments::Pending<'_>>::push\(move (_\d+), move (_\d+)\)", line
            ):
                if self.g.defs[m[1]] != {"&mut " + self.pending}:
                    raise ValueError("Continuation written to another stack")
                expr = self.g.origin(m[2])
                tag = re.match(r"judgments::Pending::<'_>::(\w+)", expr)
                if not tag:
                    raise ValueError(f"Unknown pending frame {expr}")
                args = re.findall(r"(?:move|copy) (_\d+)", expr)
                events.append(("push", tag[1], tuple(self.field(a) for a in args)))
            elif "Vec::<Handle<Term>>::len(" in line:
                self.check_bindings(line)
                events.append(("save", self.field(line.split(" = ", 1)[0])))
            elif m := re.search(
                r"Vec::<Handle<Term>>::(push|truncate)\(move (_\d+), (?:move|copy) (_\d+)\)",
                line,
            ):
                self.check_bindings(line)
                events.append(
                    ("bind" if m[1] == "push" else "truncate", self.field(m[3]))
                )
            elif m := re.match(rf"{self.current} = (.*);$", line):
                expr = self.g.origin(m[1])
                if tag := re.match(r"Operation::<'_>::(\w+)", expr):
                    events.append(
                        (
                            "run",
                            tag[1],
                            tuple(
                                self.field(a)
                                for a in re.findall(r"(?:copy|move) (_\d+)", expr)
                            ),
                        )
                    )
                elif pc not in self.g.cleanup and expr != "_3":
                    raise ValueError(f"Unexpected operation {expr}")
            elif m := re.match(rf"{self.value} = (.*);$", line):
                expr = self.g.origin(m[1])
                if tag := re.match(r"JudgmentValue::(\w+)", expr):
                    args = re.findall(r"(?:move|copy) (_\d+)", expr)
                    if tag[1] == "Inferred" and len(args) == 1:
                        returned = self.g.origin(args[0])
                        subst = re.fullmatch(
                            r"substitute\(move _\d+, move (_\d+), move (_\d+)\)",
                            returned,
                        )
                        if subst:
                            events.append(
                                (
                                    "returns_substitution",
                                    self.field(subst[1]),
                                    self.field(subst[2]),
                                )
                            )
                    events.append(("deliver", tag[1]))
                else:
                    raise ValueError(f"Unexpected delivered value {expr}")
            elif m := re.search(
                r"JudgmentValue::require_(\w+)\((?:move|copy) (_\d+)\)", line
            ):
                if self.g.origin(m[2]) != self.value:
                    raise ValueError("Continuation consumes another judgment")
                events.append(("require", m[1]))
            elif "::resume(" in line:
                events.append(("resume",))
            elif m := re.search(
                r" = substitute\(move _\d+, (?:move|copy) (_\d+), (?:move|copy) (_\d+)\)",
                line,
            ):
                events.append(("substitute", self.field(m[1]), self.field(m[2])))
        return tuple(events)

    def segments(self, start, choices, before_dispatch=False, include_errors=False):
        """A finite path summary between loop heads, with every other branch open."""
        work = [(start, (), True)]
        seen = set()
        done = set()
        while work:
            pc, trace, first = work.pop()
            if (pc, trace, first) in seen:
                continue
            seen.add((pc, trace, first))
            if len(trace) > 24:
                raise ValueError("Unexpected scheduler cycle between loop heads")
            if before_dispatch and pc == self.op_switch:
                done.add(trace)
                continue
            if not first and pc in {self.outer, self.pop}:
                done.add(trace + (("dispatch" if pc == self.outer else "pop",),))
                continue
            result = self.g.result_class(pc)
            if result == "error":
                if include_errors:
                    done.add(trace + (("refuse",),))
                continue
            if result == "ok":
                done.add(trace + (("ok",),))
                continue
            new_trace = trace + self.events[pc]
            next_blocks = [choices[pc]] if pc in choices else self.g.targets(pc)
            if not next_blocks and self.g.blocks[pc][-1] == "return;":
                raise ValueError("Return without classified result")
            work.extend((dst, new_trace, False) for dst in next_blocks)
        return done

    def resume(self, name, compared=None):
        routes = {
            self.frame_switch: self.arm(self.frame_switch, "Pending", name),
            self.inner_switch: self.arm(self.inner_switch, "Pending", name),
        }
        if compared:
            routes[self.compared_switch] = self.arm(
                self.compared_switch, "Compared", compared
            )
        return self.segments(self.frame_switch, routes)

    def dispatch(self, operation, term=None):
        routes = {self.op_switch: self.arm(self.op_switch, "Operation", operation)}
        if term:
            routes[self.term_switch] = self.arm(self.term_switch, "Term", term)
        return self.segments(self.op_switch, routes)
