"""Execute the compiled Check and lambda-check frames on ordinary arena rows."""

import re
from pathlib import Path
from textwrap import indent

from soundness.driver_flow.application_miss import Application, Request
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.public_entries import check_wrappers
from soundness.driver_flow.root_check import query_fields
from soundness.driver_flow.schedule import Schedule
from soundness.driver_flow.signature_mir import require, strip_outer

HERE = Path(__file__).parent
ROWS = {
    "Variable": "var",
    "Constant": "const",
    "Sort": "sort",
    "Pi": "pi",
    "Lambda": "lam",
    "Apply": "app",
}
FIELDS = {
    "Operation": {"Check": "term expected", "CheckFormed": "term expected sort"},
    "Pending": {
        "CheckExpected": "term expected",
        "CheckScope": "prefix",
        "CheckActual": "expected shared_type",
        "CheckLambdaDomain": "domain body expected_domain codomain",
        "CheckLambdaAnnotation": "domain body expected_domain codomain shared_domain",
    },
    "Compared": {
        "Check": "expected actual",
        "Annotation": "domain body expected_domain codomain",
    },
    "CoreError": {"TypeMismatch": "expected actual"},
}


class Check(Application):
    def __init__(self, s, answers):
        super().__init__(s, answers)
        self.frames = []
        self.ctx = "ctx"
        self.rows = {}

    def value(self, expr):
        expr = strip_outer(expr)
        if expr == strip_outer(self.s.binding_place):
            return "bindings"
        if m := re.fullmatch(r"(.+) as (Check\w*|Annotation|Lambda|Pi)", expr):
            obj = self.value(m[1])
            require(obj[0].split(".")[-1] == m[2], "wrong Check projection")
            return ("payload", *obj[1:])
        return super().value(expr)

    def assignment(self, rhs):
        if rhs == "JudgmentValue::Checked":
            return ("Checked",)
        if m := re.fullmatch(
            r"(judgments::Pending::<'_>|Compared|Operation::<'_>|CoreError)::(\w+) \{ (.+) \}",
            rhs,
        ):
            kind = m[1].replace("judgments::", "").removesuffix("::<'_>")
            fields = [x.split(": ", 1) for x in m[3].split(", ")]
            require(
                [k for k, _ in fields] == FIELDS[kind][m[2]].split(),
                "changed Check frame layout",
            )
            return (kind + "." + m[2], *(self.value(v) for _, v in fields))
        return super().assignment(rhs)

    def call(self, name, args):
        if name == "Vec::<judgments::Pending<'_>>::push":
            require(
                args[0] == ("place", self.s.pending), "Check used a different worklist"
            )
            self.frames.append(args[1])
            return "unit"
        if name == "Vec::<Handle<Term>>::len":
            require(args == ("bindings",), "saved wrong bindings")
            return f"({self.ctx}).length"
        if name == "Vec::<Handle<Term>>::push":
            require(args[0] == "bindings", "extended wrong bindings")
            self.ctx = f"({self.ctx} ++ [{args[1]}])"
            return "unit"
        if name == "Vec::<Handle<Term>>::truncate":
            require(args[0] == "bindings", "restored wrong bindings")
            self.ctx = f"(({self.ctx}).take {args[1]})"
            return "unit"
        if name == "JudgmentValue::require_checked":
            require(args == (("Checked",),), "resumed check with a non-check result")
            return "unit"
        if name == "term::TermArena::get":
            arena, h = args
            require(arena == "arena", "wrong Check arena")
            if h not in self.rows:
                self.rows[h] = self.request("row", h)
            return self.rows[h]
        if name == "term::TermArena::structurally_equal":
            arena, a, b = args
            require(arena == "arena", "wrong Check annotation arena")
            return self.request("structural", a, b)
        if name == "Option::<Sort>::Some":
            return ("Some", *args)
        return super().call(name, args)

    def request(self, tag, *args):
        # Rust reads the subject twice before any mutable operation on the ordinary branch.
        # Re-read every handle after an operation that can change the arena.
        if tag in ("sort", "head", "infer", "compare", "child", "insert"):
            self.rows.clear()
        if tag in ("sort", "head", "infer", "compare", "child"):
            args = (self.ctx, *args)
        return super().request(tag, *args)

    def enter(self, enum, tag, bindings):
        s = self.s
        switch = {
            "Operation": s.op_switch,
            "inner": s.inner_switch,
            "outer": s.frame_switch,
            "Compared": s.compared_switch,
        }[enum]
        group = "Pending" if enum in ("inner", "outer") else enum
        return self.block(s.arm(switch, group, tag), bindings)

    def run(self):
        s = self.s
        op = self.enter(
            "Operation",
            "Check",
            {s.current: ("Operation.Check", "witness", "expected")},
        )
        for _ in range(24):
            tag, *args = op
            if tag == "Operation.CheckFormed":
                op = self.enter("Operation", "CheckFormed", {s.current: op})
            elif tag == "Operation.Check":
                self.ctx = self.request("child", *args)
                op = ("Checked",)
            elif tag == "Err":
                if args[0] == "failure":
                    return "none"
                _, exp, got = args[0]
                require(
                    args[0][0] == "CoreError.TypeMismatch", "unexpected Check refusal"
                )
                return f"some (.mismatch {exp} {got}, state)"
            elif tag == "Checked":
                if not self.frames:
                    return f"some (.checked {self.ctx}, state)"
                frame = self.frames.pop()
                op = self.enter(
                    "outer",
                    frame[0].split(".")[-1],
                    {s.popped: ("Some", frame), s.value: op},
                )
            elif tag == "Infer":
                h = self.request("infer", *args)
                frame = self.frames.pop()
                op = self.enter(
                    "inner", frame[0].split(".")[-1], {s.frame: frame, s.inferred: h}
                )
            elif tag == "Convert":
                require(args[0][0] == "ordinary", "changed Check reduction policy")
                equal = self.request("compare", *args[0][1:])
                pending, frame = self.frames.pop()
                require(pending == "Compared", "changed Check comparison continuation")
                site = s.arm(s.compared_switch, "Compared", frame[0].split(".")[-1])
                disc = only(
                    re.findall(
                        r"discriminant\((_\d+)\)", s.g.blocks[s.compared_switch][-2]
                    ),
                    "comparison frame",
                )
                reg = only(
                    re.findall(r" = copy (_\d+);", s.g.blocks[site][-2]),
                    "comparison result",
                )
                require(
                    s.g.origin(reg).startswith("JudgmentValue::require_converted("),
                    "Check ignores compare",
                )
                op = self.block(site, {disc: frame, reg: equal})
            else:
                raise ValueError(f"unreviewed Check operation {tag}")
        raise ValueError("Check did not return to its caller")


def expression(s, answers=()):
    try:
        return Check(s, answers).run()
    except Request as q:

        def follow(answer):
            return expression(s, (*answers, answer))

        i = len(answers)
        name = f"h{i}"
        if q.op == "row":
            # Group identical MIR continuations, retaining every ordinary discriminant.
            branches = {}
            for tag, ctor in ROWS.items():
                fields = (f"a{i}", f"b{i}") if tag in ("Pi", "Lambda") else ()
                body = follow((tag, *fields))
                branches.setdefault(body, []).append((ctor, fields))
            result = f"match ops.row state {q.inputs} with\n| none => none"
            for body, pats in branches.items():
                for ctor, fields in pats:
                    binders = [
                        x if re.search(r"\b" + x + r"\b", body) else "_" for x in fields
                    ]
                    value = " ".join(("." + ctor, *binders))
                    result += f"\n| some ({value})"
                result += " =>\n" + indent(body, "  ")
            return result
        if q.op == "structural":
            return (
                f"if ops.structural state {q.inputs} then\n"
                + indent(follow(True), "  ")
                + "\nelse\n"
                + indent(follow(False), "  ")
            )
        if q.op == "child":
            return (
                f"do\n  let (out,state) ← child {q.inputs} state\n  match out with\n"
                f"  | .mismatch e a => some (.mismatch e a, state)\n  | .checked {name} =>\n"
                + indent(follow(name), "    ")
            )
        line = f"do\n  let ({name},state) ← ops.{q.op} state {q.inputs}\n"
        if q.op in ("sort", "head"):
            require(
                follow(("Err", "failure")) == "none",
                "Check continued on failed " + q.op,
            )
            return line + indent(follow(("Ok", name)), "  ")
        if q.op == "compare":
            return line + indent(
                f"if {name} then\n"
                + indent(follow(True), "  ")
                + "\nelse\n"
                + indent(follow(False), "  "),
                "  ",
            )
        return line + indent(follow(name), "  ")


def render(s):
    for tag in ROWS:
        require(tag in s.variants["Term"], "missing ordinary discriminant " + tag)
    src = (HERE / "check_formed.lean.in").read_text(encoding="utf-8-sig")
    return src.replace("-- INSERT COMPILED CHECK", indent(expression(s), "  "))


def handoffs(s):
    """Check that dispatch and result delivery actually reach their respective loop heads."""
    routes = [s.dispatch("Check"), s.dispatch("CheckFormed")]
    for tag, value in (
        ("CheckExpected", "inferred"),
        ("CheckActual", "inferred"),
        ("CheckLambdaDomain", "inferred"),
        ("CheckLambdaAnnotation", "checked"),
        ("CheckScope", "checked"),
        ("Compared", "converted"),
    ):
        arms = ("Annotation", "Check") if tag == "Compared" else (None,)
        for arm in arms:
            paths = s.resume(tag, arm)
            require(
                paths and all(path[0] == ("require", value) for path in paths),
                "Check continuation consumes another result",
            )
            routes.append(paths)
    for paths in routes:
        for path in paths:
            ending = {"run": ("dispatch",), "deliver": ("pop",)}.get(path[-2][0])
            require(
                ending == path[-1], "Check bypassed the next operation or pending frame"
            )


def controls(s, body, change_block):
    def local(pc, arm, slot):
        return only(
            (
                line.split(" = ", 1)[0]
                for line in s.g.blocks[pc]
                if f" as {arm}).{slot}:" in line
            ),
            "frame member",
        )

    def copied(pc, before, after):
        return change_block(
            body,
            s,
            pc,
            lambda src: src.replace(f" = copy {before};", f" = copy {after};"),
        )

    # The first inference must form the submitted goal before checking the witness.
    start = s.arm(s.op_switch, "Operation", "Check")
    infer = s.g.edges[start]["return"]
    yield "InferWitnessBeforeGoal", copied(
        infer, local(start, "Check", 1), local(start, "Check", 0)
    )

    # The extended context must contain the submitted annotation even when the two
    # domains are distinct handles accepted by structural or contextual comparison.
    start = s.arm(s.compared_switch, "Compared", "Annotation")
    yes = s.g.edges[start]["otherwise"]
    yield "BindExpectedAnnotation", copied(
        yes, local(start, "Annotation", 0), local(start, "Annotation", 2)
    )

    # A structurally equal annotation skips only its recursive formation check.
    start = s.arm(s.inner_switch, "Pending", "CheckLambdaDomain")
    pc = start
    visited = set()
    while "term::TermArena::structurally_equal(" not in s.g.blocks[pc][-1]:
        require(pc not in visited, "missing structural annotation test")
        visited.add(pc)
        edges = s.g.edges[pc]
        pc = edges["return"] if "return" in edges else edges["0"]

    branch = s.g.edges[pc]["return"]
    no, yes = (s.g.edges[branch][v] for v in ("0", "otherwise"))
    yield "SkipDifferentAnnotation", change_block(
        body,
        s,
        branch,
        lambda src: src.replace(
            f"0: bb{no}, otherwise: bb{yes}", f"0: bb{yes}, otherwise: bb{yes}"
        ),
    )


def check(lean, out, s, body, typing, term, mir, run_lean, change_block):
    check_wrappers(mir)
    require(
        query_fields(mir)[0] == ["actual", "expected", "carrier"],
        "changed ordinary query",
    )
    handoffs(s)
    run_lean(lean, out, "CheckFormed", render(s))
    protocol = (HERE / "check_formed_protocol.lean").read_text(encoding="utf-8-sig")
    log = run_lean(lean, out, "CheckFormedProtocol", protocol)
    for name, axioms in (
        ("forms_goal", "propext, Quot.sound"),
        ("restores_scope", "propext, Classical.choice, Quot.sound"),
    ):
        require(
            f"'Omega.DriverFlow.CheckFormed.{name}' depends on axioms: [{axioms}]"
            in log.splitlines(),
            "Check theorem dependencies changed",
        )
    examples = (HERE / "check_formed_examples.lean").read_text(encoding="utf-8-sig")
    run_lean(lean, out, "CheckFormedExamples", examples)
    tested = []
    for name, mutated in controls(s, body, change_block):
        module = name + "Check"
        altered = render(Schedule(Graph(mutated), typing, term))
        run_lean(
            lean, out, module, "set_option linter.unusedVariables false\n" + altered
        )
        run_lean(
            lean,
            out,
            name,
            examples.replace("import CheckFormed", "import " + module, 1),
            "Tactic `decide` proved that the proposition",
        )
        tested.append(name)
    return {"ordinary_rows": list(ROWS), "controls": tested}
