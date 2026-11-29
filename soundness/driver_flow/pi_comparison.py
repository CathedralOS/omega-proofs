"""Execute the compiled Pi/Pi comparison callbacks and emit their child requests."""

import re
from pathlib import Path
from textwrap import indent

from soundness.driver_flow.comparison_callbacks import bodies
from soundness.driver_flow.head_program import region
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.schedule import variants
from soundness.driver_flow.signature_mir import State, require, strip_outer
from soundness.levels.check_rust import replace_once
from soundness.typing.compiled_leaf import function

FIELDS = {
    "comparison::Terms": ("payload", ("left", "right")),
    "Query::<'_>": ("payload", ("terms", "shared_type", "retained")),
    "TypeTail::Binders": ("Binders", ("domain", "codomains")),
    "comparison::Work::<'_>::TypeSort": ("TypeSort", ("types", "tail", "retained")),
    "comparison::Work::<'_>::TypesCompared": ("TypesCompared", ("tail", "retained")),
    "comparison::Work::<'_>::BinderCodomainSort": (
        "BinderCodomainSort",
        ("codomains", "retained"),
    ),
    "comparison::Step::<'_>::Infer": ("Infer", ("term", "next")),
    "comparison::Step::<'_>::Compare": ("Compare", ("query", "next")),
}
CONTEXT = ("payload", "bindings")


class Request(Exception):
    def __init__(self, kind, args):
        self.kind = kind
        self.operands = " ".join(args)


class PiState(State):
    def __init__(self, forms, tags, answers):
        super().__init__({})
        self.forms = forms
        self.tags = tags
        self.answers = answers
        self.index = 0
        self.bindings = []

    def request(self, kind, *args):
        i = self.index
        if i == len(self.answers):
            raise Request(kind, args)
        self.index += 1
        return self.answers[i]

    def scope(self):
        return "(ctx ++ [" + ", ".join(self.bindings) + "])" if self.bindings else "ctx"

    def invoke(self, helper, args):
        outer = self.env
        self.env = {f"_{n}": a for n, a in enumerate(args, 1)}
        try:
            return region(self.forms[helper], self, 0, {})
        finally:
            self.env = outer

    def value(self, expr):
        raw = strip_outer(expr)
        if m := re.fullmatch(
            r"(.+) as (Pi|TypeSort|TypesCompared|Binders|BinderCodomainSort)", raw
        ):
            val = self.value(m[1])
            require(val[0] == m[2], "MIR read fields of a different comparison variant")
            return ("payload", *val[1:])
        return super().value(expr)

    def assignment(self, rhs):
        if rhs == "Option::<comparison::Work<'_>>::None":
            return ("None",)
        if m := re.fullmatch(
            r"move (_\d+) as &dyn std::ops::Fn\(u32\) -> bool \(PointerCoercion\(Unsize, Implicit\)\)",
            rhs,
        ):
            return self.value(m[1])
        if m := re.fullmatch(r"\((move _\d+), (move _\d+)\)", rhs):
            return ("payload", self.value(m[1]), self.value(m[2]))
        if m := re.fullmatch(r"(.+?) \{ (.+) \}", rhs):
            name, raw = m.groups()
            require(name in FIELDS, "unsupported comparison constructor " + name)
            tag, fields = FIELDS[name]
            items = [f.split(": ", 1) for f in raw.split(", ")]
            require(
                tuple(k for k, v in items) == fields,
                "comparison constructor changed " + name,
            )
            return (tag, *(self.value(v) for k, v in items))
        return super().assignment(rhs)

    def call(self, name, args):
        if name in self.forms:
            return self.invoke(name, args)
        if name == "term::TermArena::get":
            arena, h = args
            require(
                arena == "arena" and h in ("left", "right"),
                "Pi dispatch read another head",
            )
            return ("Pi", "ld", "lc") if h == "left" else ("Pi", "rd", "rc")
        if name == "discriminant" and args[0][0] in self.tags:
            return self.tags[args[0][0]]
        if name in (
            "JudgmentValue::require_inferred",
            "JudgmentValue::require_converted",
        ):
            [(tag, value)] = args
            require(name.endswith(tag), "comparison used wrong child result")
            return value
        if name == "inferred_sort":
            arena, ctx, term, inferred, budget = args
            require(
                (arena, ctx, budget) == ("arena", CONTEXT, "budget"),
                "different sort callback state",
            )
            return self.request("sort", self.scope(), term, inferred)
        if name == "Term::Sort":
            return ("sort", args[0])
        if name == "term::TermArena::insert":
            arena, (tag, sort) = args
            require(
                (arena, tag) == ("arena", "sort"),
                "inserted a different sort in Pi comparison",
            )
            return self.request("insert", sort)
        if name == "Vec::<Handle<Term>>::push":
            require(args[0] == "bindings", "extended a different binding vector")
            self.bindings.append(args[1])
            return "unit"
        if name == "Option::<comparison::Work<'_>>::Some":
            return ("Some", args[0])
        if name == "comparison::Step::<'_>::Complete":
            return ("Complete", args[0])
        if (
            name == "discriminant"
            or name.endswith((" as Try>::branch", ">::from_residual"))
            or name == "Result::<comparison::Step<'_>, CoreError>::Ok"
        ):
            return super().call(name, args)
        raise ValueError("unsupported Pi comparison operation " + name)

    def walk(self):
        pair = ("payload", "left", "right")
        current = self.invoke(
            "enter_heads",
            ("arena", CONTEXT, ("payload", pair, "shared", "retained"), "budget"),
        )
        for _ in range(12):
            if current == ("Err", "sort-error"):
                return ".failed"
            tag, step = current
            require(tag == "Ok", "unhandled Pi comparison error")
            if step[0] == "Complete":
                return ".done " + str(step[1]).lower()
            if step[0] == "Infer":
                _, term, work = step
                value = ("inferred", self.request("infer", self.scope(), term))
            else:
                require(step[0] == "Compare", "unexpected comparison request")
                _, (_, (_, left, right), carrier, retained), next_work = step
                require(
                    retained == "retained", "Pi child changed the retained declarations"
                )
                answer = self.request("compare", self.scope(), left, right, carrier)
                if next_work == ("None",):
                    return ".done " + str(answer).lower()
                require(next_work[0] == "Some", "invalid comparison continuation")
                work = next_work[1]
                value = ("converted", answer)
            current = self.invoke("resume", (work, "arena", CONTEXT, value, "budget"))
        raise ValueError("unhandled Pi continuation cycle")


def program(forms, tags, answers=()):
    try:
        return PiState(forms, tags, answers).walk()
    except Request as q:
        i = len(answers)
        require(i < 12, "unhandled Pi comparison depth")

        def child(a):
            return indent(program(forms, tags, (*answers, a)), "  ")

        call = "." + q.kind + " " + q.operands
        if q.kind == "compare":
            return call + "\n(\n" + child(False) + ")\n(\n" + child(True) + ")"
        if q.kind == "sort":
            return (
                call
                + "\n(\n"
                + child(("Err", "sort-error"))
                + f")\n(fun t{i} =>\n"
                + child(("Ok", f"t{i}"))
                + ")"
            )
        return call + f" (fun h{i} =>\n" + child(f"h{i}") + ")"


def forms_and_tags(mir, typing, term):
    f = {k: v for k, v in bodies(mir).items() if k in ("resume", "enter_heads")}
    for name in ("terms", "type_comparison", "comparison::infer", "compare"):
        f[name] = function(mir, re.escape(name))
    f["comparison::Terms::at"] = function(mir, r"comparison::<impl [^\n]+>::at")
    work = variants(typing.replace("pub(super) enum Work", "enum Work"), "Work")
    tail = variants(
        typing.replace("pub(super) enum TypeTail", "enum TypeTail"), "TypeTail"
    )
    terms = variants(term.replace("pub enum Term", "enum Term"), "Term")
    tags = {
        k: work.index(k) for k in ("TypeSort", "TypesCompared", "BinderCodomainSort")
    }
    return f, {**tags, "Pi": terms.index("Pi"), "Binders": tail.index("Binders")}


def render(forms, tags):
    template = Path(__file__).with_name("PiProgram.lean.in").read_text(encoding="utf8")
    expr = program({k: Graph(v) for k, v in forms.items()}, tags)
    return template.replace("-- COMPILED", indent(expr, "  "))


def resume_driver(schedule):
    expected = {
        (
            ("resume",),
            ("push", "Conversion", ("Infer.1",)),
            ("run", "Infer", ("Infer.0",)),
            ("dispatch",),
        ),
        (("resume",), ("deliver", "Converted"), ("pop",)),
        (
            ("resume",),
            ("push", "Conversion", ("Some.0",)),
            ("run", "Convert", ("Compare.0",)),
            ("dispatch",),
        ),
        (("resume",), ("run", "Convert", ("Compare.0",)), ("dispatch",)),
    }
    require(
        set(schedule.resume("Conversion")) == expected,
        "wrong comparison step or continuation in driver",
    )
    g = schedule.g
    pc, line = only(
        (
            (pc, line)
            for pc in g.normal
            for line in g.blocks[pc]
            if "as Compare).1: std::option::Option<typing::judgments::comparison::Work"
            in line
        ),
        "optional child continuation",
    )
    opt = line.split(" = ", 1)[0]
    switch = re.fullmatch(r"switchInt\(move (_\d+)\) -> .*", g.blocks[pc][-1])
    require(
        switch and g.origin(switch[1]) == f"discriminant({opt})",
        "compared a different continuation",
    )
    some = g.edges[pc]["1"]
    require(
        any(
            f"(({opt} as Some).0: typing::judgments::comparison::Work" in line
            for line in g.blocks[some]
        )
        and ">::push(" in g.blocks[some][-1],
        "present continuation did not resume",
    )


def controls(forms):
    graph = Graph(forms["enter_heads"])
    pair = only(
        (
            pc
            for pc in graph.normal
            if any(".1: term::Term) as Pi).1:" in line for line in graph.blocks[pc])
        ),
        "Pi/Pi destructuring",
    )
    fields = [l for l in graph.blocks[pair] if " as Pi)." in l]
    right = only(
        (l for l in fields if ".1: term::Term) as Pi).1:" in l), "right Pi codomain"
    )
    other = right.replace(".1: term::Term) as Pi)", ".0: term::Term) as Pi)")
    yield (
        "PiRepeatedCodomain",
        {**forms, "enter_heads": replace_once(forms["enter_heads"], right, other)},
    )
    rd = only(
        (l.split()[0] for l in fields if ".1: term::Term) as Pi).0:" in l),
        "right domain",
    )
    binder = only(
        (
            l
            for pc in graph.normal
            for l in graph.blocks[pc]
            if " = TypeTail::Binders {" in l
        ),
        "domain for extended context",
    )
    wrong = re.sub(r"domain: move _\d+,", f"domain: copy {rd},", binder)
    yield (
        "PiRightDomain",
        {**forms, "enter_heads": replace_once(forms["enter_heads"], binder, wrong)},
    )


def check(lean, out, mir, typing, term, run_lean, schedule):
    resume_driver(schedule)
    forms, tags = forms_and_tags(mir, typing, term)
    run_lean(lean, out, "PiProgram", render(forms, tags))
    laws = Path(__file__).with_name("PiProtocol.lean").read_text(encoding="utf8")
    run_lean(lean, out, "PiProtocol", laws)
    checked = []
    for name, changed in controls(forms):
        run_lean(
            lean,
            out,
            name,
            "set_option linter.unusedVariables false\n"
            + render(changed, tags)
            + "\n"
            + laws.removeprefix("import PiProgram\n"),
            "unsolved goals",
        )
        checked.append(name)
    return checked
