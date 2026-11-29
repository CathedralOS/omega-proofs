"""Translate the compiled application-miss frames with their actual child returns."""

import re
from pathlib import Path
from textwrap import indent

from soundness.driver_flow.handle_values import delivery, inputs
from soundness.driver_flow.head_program import region
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.schedule import Schedule
from soundness.driver_flow.signature_mir import State, require, strip_outer

HERE = Path(__file__).parent
FIELDS = {
    "ApplyFunction": ("function", "argument"),
    "ApplyArgument": ("domain", "codomain", "argument"),
    "ApplyDomain": ("domain", "codomain", "argument", "argument_type"),
    "Argument": ("domain", "codomain", "argument", "argument_type"),
    "ApplyPair": ("argument", "codomain"),
    "Check": ("term", "expected"),
    "NotAFunction": ("function", "actual_type"),
    "ArgumentTypeMismatch": ("expected", "actual"),
}


class Request(Exception):
    def __init__(self, op, args):
        self.op = op
        self.inputs = " ".join(args)


class Handoff(Exception):
    pass


class Registers(dict):
    # A write of the next operation, delivered judgment or function result is
    # the end of this frame. Schedule separately checks the following loop edge.
    def __init__(self, initial, exits):
        super().__init__(initial)
        self.exits = exits

    def __setitem__(self, key, value):
        if key in self.exits:
            raise Handoff(value)
        super().__setitem__(key, value)


class Application(State):
    def __init__(self, schedule, answers):
        super().__init__({})
        self.s = schedule
        self.answers = iter(answers)
        self.frame = None

    def request(self, tag, *args):
        try:
            return next(self.answers)
        except StopIteration:
            raise Request(tag, args) from None

    def value(self, expr):
        if m := re.fullmatch(
            r"(.+) as (Apply|Pi|ApplyFunction|ApplyArgument|ApplyDomain|Argument)",
            strip_outer(expr),
        ):
            val = self.value(m[1])
            require(val[0] == m[2], "wrong application variant")
            return ("payload", *val[1:])
        return super().value(expr)

    def assignment(self, rhs):
        if m := re.fullmatch(
            r"(?:judgments::Pending::<'_>|Compared|Operation::<'_>|CoreError)::(\w+) \{ (.+) \}",
            rhs,
        ):
            members = [f.split(": ", 1) for f in m[2].split(", ")]
            require(
                tuple(k for k, v in members) == FIELDS[m[1]],
                "changed application fields",
            )
            return (m[1], *(self.value(v) for k, v in members))
        return super().assignment(rhs)

    def call(self, name, args):
        if name == "Vec::<judgments::Pending<'_>>::push":
            require(
                args[0] == ("place", self.s.pending) and self.frame is None,
                "overwrote application continuation",
            )
            self.frame = args[1]
            return "unit"
        if name == "typing::Context::signature":
            require(args == ("context",), "another application context")
            return "signature"
        if name in ("weak_head_normalize", "inferred_sort"):
            arena, context, *handles, budget = args
            require((arena, budget) == ("arena", "budget"), "another application state")
            normal = name == "weak_head_normalize"
            require(
                context == ("signature" if normal else "context"),
                "another application signature",
            )
            return self.request("head" if normal else "sort", *handles)
        if name in ("term::TermArena::get", "term::TermArena::node"):
            arena, h = args
            require(arena == "arena", "another application arena")
            return self.request("product" if name.endswith("::get") else "pair", h)
        if name == "discriminant" and args[0][0] in self.s.variants["Term"]:
            return self.s.variants["Term"].index(args[0][0])
        if name == "term::TermArena::insert":
            arena, (tag, l) = args
            require((arena, tag) == ("arena", "Sort"), "inserted a different carrier")
            return self.request("insert", l)
        if name == "substitute":
            arena, body, arg = args
            require(arena == "arena", "another remap arena")
            return self.request("replace", body, arg)
        for prefix in (
            "Operation::<'_>::",
            "JudgmentValue::",
            "judgments::Pending::<'_>::",
            "Term::",
            "Query::<'_>::",
        ):
            if name.startswith(prefix):
                tag = name.removeprefix(prefix)
                require(
                    tag
                    in ("Infer", "Convert", "Inferred", "Compared", "Sort", "ordinary"),
                    "unrecognized application call",
                )
                return (tag, *args)
        return super().call(name, args)

    def block(self, pc, bindings):
        s = self.s
        self.env = Registers(
            {
                "_1": "arena",
                s.context: "context",
                s.g.binding("budget"): "budget",
                **bindings,
            },
            (s.current, s.value, "_0"),
        )
        try:
            region(s.g, self, pc, {})
        except Handoff as returned:
            return returned.args[0]
        raise ValueError("application path lost its child, error or result")

    def run(self):
        s = self.s
        pc = s.arm(s.term_switch, "Term", "Apply")
        inspected = only(
            re.findall(r"discriminant\((_\d+)\)", s.g.blocks[s.term_switch][-2]),
            "application subject",
        )
        value = self.block(pc, {inspected: ("Apply", "function", "argument")})
        resumed = set()
        while True:
            frame, self.frame = self.frame, None
            kind, *args = value
            if kind == "Inferred":
                return "some (.returned " + args[0] + ",state)"
            if kind == "Err":
                error = args[0]
                if error == "failure":
                    return "none"
                tag, one, two = error
                return (
                    "some (."
                    + {
                        "NotAFunction": "notFunction",
                        "ArgumentTypeMismatch": "mismatch",
                    }[tag]
                    + " "
                    + one
                    + " "
                    + two
                    + ",state)"
                )
            if kind == "Check":
                require(frame[0] == "ApplyPair", "pair check lost continuation")
                return f"some (.pairCheck {args[0]} {args[1]} {frame[2]},state)"
            require(
                frame and frame[0] not in resumed,
                "new application driver cycle or missing frame",
            )
            resumed.add(frame[0])
            if kind == "Infer":
                k = self.request("infer", *args)
                value = self.block(
                    s.arm(s.inner_switch, "Pending", frame[0]),
                    {s.frame: frame, s.inferred: k},
                )
            else:
                require(
                    kind == "Convert"
                    and frame[0] == "Compared"
                    and args[0][0] == "ordinary",
                    "wrong application child",
                )
                yes = self.request("compare", *args[0][1:])
                start = s.arm(s.compared_switch, "Compared", "Argument")
                framevar = only(
                    re.findall(
                        r"discriminant\((_\d+)\)", s.g.blocks[s.compared_switch][-2]
                    ),
                    "argument frame",
                )
                branch = (
                    s.g.blocks[start][-2]
                    .split(" = ")[1]
                    .removeprefix("copy ")
                    .removesuffix(";")
                )
                require(
                    s.g.origin(branch).startswith("JudgmentValue::require_converted("),
                    "ignored comparison result",
                )
                value = self.block(start, {framevar: frame[1], branch: yes})


def expression(s, answers=()):
    try:
        return Application(s, answers).run()
    except Request as q:

        def follow(value):
            return expression(s, (*answers, value))

        i = len(answers)
        value = f"h{i}"
        if q.op == "product":
            miss = {follow((tag,)) for tag in s.variants["Term"] if tag != "Pi"}
            return (
                f"match ops.product {q.inputs} with\n| none => none\n| some none => "
                + only(miss, "non-Pi exits")
                + "\n| some (some (domain,codomain)) =>\n"
                + indent(follow(("Pi", "domain", "codomain")), "  ")
            )
        if q.op == "pair":
            paths = {follow((tag,)) for tag in s.variants["Term"] if tag != "Pair"}
            return (
                f"match ops.pair {q.inputs} with\n| none => none\n| some true => "
                + follow(("Pair",))
                + "\n| some false =>\n"
                + indent(only(paths, "non-pair paths"), "  ")
            )
        prefix = f"do\n  let ({value},state) ← ops.{q.op} state {q.inputs}\n"
        if q.op in ("head", "sort"):
            require(
                follow(("Err", "failure")) == "none",
                "application recovered from a failed head or sort",
            )
            return prefix + indent(follow(("Ok", value)), "  ")
        if q.op == "compare":
            return prefix + indent(
                f"if {value} then\n"
                + indent(follow(True), "  ")
                + "\nelse\n"
                + indent(follow(False), "  "),
                "  ",
            )
        return prefix + indent(follow(value), "  ")


def render(s):
    return (
        (HERE / "ApplicationMiss.lean.in")
        .read_text(encoding="utf8")
        .replace("-- COMPILED", indent(expression(s), "  "))
    )


def check(lean, out, s, body, typing, term, run_lean, change_block):
    program = render(s)
    run_lean(lean, out, "ApplicationMiss", program)
    protocol = (HERE / "ApplicationMissProtocol.lean").read_text(encoding="utf8")
    log = run_lean(lean, out, "ApplicationMissProtocol", protocol)
    for theorem in ("returned", "not_function"):
        require(
            f"'Omega.DriverFlow.ApplicationMiss.{theorem}' depends on axioms: [propext, Quot.sound]"
            in log.splitlines(),
            "application-miss axioms changed",
        )

    # Return the supplied argument despite performing the substitution, or take
    # the substitution edge after a negative comparison.
    start = s.arm(s.compared_switch, "Compared", "Argument")
    refusal = s.g.edges[start]["0"]
    positive = s.g.edges[start]["otherwise"]
    pc, result = delivery(s, positive)
    subst = only(
        (line for line in s.g.blocks[positive] if " = substitute(" in line),
        "successful substitution",
    )
    arg = inputs(subst)[-1]
    local = only(
        re.findall(r"^copy (_\d+)$", only(s.g.defs[arg], "argument copy")),
        "live argument",
    )
    require(
        " as Argument).2:" in s.g.origin(local),
        "expected the actual argument in the compared frame",
    )
    wrong = change_block(
        body,
        s,
        pc,
        lambda lines: lines.replace(
            "JudgmentValue::Inferred(move " + result + ")",
            "JudgmentValue::Inferred(copy " + local + ")",
        ),
    )
    swapped = change_block(
        body,
        s,
        start,
        lambda lines: lines.replace(
            f"0: bb{refusal}, otherwise: bb{positive}",
            f"0: bb{positive}, otherwise: bb{positive}",
        ),
    )
    control = """
open Omega.DriverFlow.ApplicationMiss
private def ops (yes : Bool) : Operations Nat Nat where
  infer s h := some (h+1,s+1)
  head s h := some (h,s+1)
  product _ := some (some (4,9))
  pair _ := some false
  sort s _ _ := some (2,s+1)
  insert s _ := some (8,s+1)
  compare s _ _ _ := some (yes,s+1)
  replace s b a := some (b+a,s+1)
example : run (ops true) 0 3 6 = some (.returned 15,8) := by decide
example : run (ops false) 0 3 6 = some (.mismatch 4 7,7) := by decide
"""
    run_lean(lean, out, "ApplicationMissControl", "import ApplicationMiss\n" + control)
    for name, changed in (
        ("WrongAppliedResult", wrong),
        ("AcceptMismatchedApplication", swapped),
    ):
        target = name + "Program"
        source = render(Schedule(Graph(changed), typing, term)).replace(
            "namespace Omega.",
            "set_option linter.unusedVariables false\nnamespace Omega.",
            1,
        )
        run_lean(lean, out, target, source)
        run_lean(
            lean,
            out,
            name,
            "import " + target + "\n" + control,
            "Tactic `decide` proved that the proposition",
        )
    return {
        "controls": [
            "wrong result after substitution",
            "mismatch continues to substitution",
        ]
    }
