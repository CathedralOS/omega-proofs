"""Interpret the compiled SharedSort arm up to its decision or delegation to enter_heads."""

import re
from pathlib import Path
from textwrap import indent

from soundness.driver_flow.comparison_callbacks import bodies, signature_projection
from soundness.driver_flow.head_program import region
from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.schedule import variants
from soundness.driver_flow.signature_mir import State, function, require, strip_outer
from soundness.levels.check_rust import replace_once
from soundness.typing.compiled_leaf import function as method


class Choice(Exception):
    """A call's result can select different Rust paths. Explore each normal outcome."""

    def __init__(self, kind, expression):
        self.kind = kind
        self.expression = expression


class ReadPair(Exception):
    pass


class Comparison(State):
    def __init__(self, forms, tags, answers):
        super().__init__(
            {
                "_1": "work",
                "_2": "arena",
                "_3": "context",
                "_4": "value",
                "_5": "budget",
            }
        )
        self.forms = forms
        self.tags = tags
        self.answers = answers
        self.index = 0
        self.current = "initial"
        self.delegated = None

    def choose(self, kind, expr):
        require(self.delegated is None, "continued after enter_heads")
        i = self.index
        if i == len(self.answers):
            raise Choice(kind, expr)
        self.index += 1
        if kind != "equal":
            self.current = f"s{i}"
        return self.answers[i], i

    def value(self, expr):
        raw = strip_outer(expr)
        if raw == "_1 as SharedSort":
            require(self.env["_1"] == "work", "wrong SharedSort input")
            return (
                "payload",
                ("payload", ("payload", "left", "right"), "shared", "retained"),
            )
        if m := re.fullmatch(
            r"move (_\d+) as &dyn std::ops::Fn\(u32\) -> bool \(PointerCoercion\(Unsize, Implicit\)\)",
            raw,
        ):
            return self.value(m[1])
        return super().value(expr)

    def assignment(self, rhs):
        if m := re.fullmatch(r"comparison::Terms \{ left: (.*?), right: (.*?) \}", rhs):
            return ("payload", *map(self.value, m.groups()))
        if m := re.fullmatch(
            r"Query::<'_> \{ terms: (.*?), shared_type: (.*?), retained: (.*?) \}", rhs
        ):
            return ("payload", *map(self.value, m.groups()))
        if m := re.fullmatch(r"\((move _\d+), (move _\d+)\)", rhs):
            return ("rows", *map(self.value, m.groups()))
        if m := re.fullmatch(r"discriminant\(\((_\d+)\.0: term::Term\)\)", rhs):
            pair = self.value(m[1])
            require(pair[0] == "rows", "enter_heads switched on a different pair")
            raise ReadPair(pair[1:])
        if rhs.startswith("move ") and "PointerCoercion(" in rhs:
            return self.value(rhs)
        return super().assignment(rhs)

    def nested(self, name, args):
        outer = self.env
        self.env = {f"_{i}": value for i, value in enumerate(args, 1)}
        try:
            return region(self.forms[name], self, 0, {})
        finally:
            self.env = outer

    def call(self, name, args):
        if name == "discriminant" and args == ("work",):
            return self.tags["SharedSort"]
        if name == "discriminant" and args[0][0] == "sort":
            return self.tags["Strict" if args[0][1] else "Type"]
        if name == "JudgmentValue::require_inferred":
            require(args == ("value",), "sort check inspected another judgment")
            return "inferred"
        if name == "inferred_sort":
            require(
                args[:2] == ("arena", "context") and args[4:] == ("budget",),
                "wrong sort-check borrows",
            )
            choice, i = self.choose(
                "sort", f"ops.sort {self.current} {args[2]} {args[3]}"
            )
            return (
                ("Err", f"e{i}")
                if choice == "error"
                else ("Ok", ("sort", choice == "strict"))
            )
        if name == "Sort::is_strict":
            (sort,) = args
            require(sort[0] == "sort", "wrong sort for strict shortcut")
            return self.nested("strict", args)
        if name == "term::TermArena::structurally_equal_dag":
            arena, left, right = args
            require(arena == "arena", "equality read a different arena")
            return self.choose("equal", f"ops.equal {self.current} {left} {right}")[0]
        if name == "head":
            return self.nested(name, args)
        if name == "typing::Context::signature":
            require(args == ("context",), "wrong context supplied to head")
            return "signature"
        if name == "weak_head_normalize_retaining::<dyn Fn(u32) -> bool>":
            require(
                args[:2] == ("arena", "signature")
                and args[3:] == ("budget", "retained"),
                "head changed arena, signature, budget or retention",
            )
            choice, i = self.choose("head", f"ops.head {self.current} {args[2]}")
            return ("Err", f"e{i}") if choice == "error" else ("Ok", f"h{i}")
        if name == "term::TermArena::get":
            require(args[0] == "arena", "head dispatch read another arena")
            return ("row", args[1])
        if name == "enter_heads":
            require(
                args[:2] == ("arena", "context") and args[3:] == ("budget",),
                "head dispatch changed arena, context or budget",
            )
            _, (_, left, right), shared, retained = args[2]
            require(retained == "retained", "head dispatch changed retention")
            try:
                self.nested(name, args)
            except ReadPair as pair:
                require(
                    pair.args[0] == (("row", left), ("row", right)),
                    "head dispatch changed an inspected row",
                )
            else:
                raise ValueError("enter_heads returned before inspecting both rows")
            self.delegated = f"ops.enter {self.current} {left} {right} {shared}"
            return "delegated-result"
        if name == "comparison::Step::<'_>::Complete":
            return ("complete", args[0])
        if (
            name == "discriminant"
            or name.endswith((" as Try>::branch", ">::from_residual"))
            or name == "Result::<comparison::Step<'_>, CoreError>::Ok"
        ):
            return super().call(name, args)
        raise ValueError(f"unmodeled comparison operation: {name}")


def program(forms, tag, answers=()):
    state = Comparison(forms, tag, answers)
    try:
        result = region(forms["resume"], state, 0, {})
    except Choice as request:
        i = len(answers)
        require(i < 12, "review new SharedSort call depth")

        def child(answer):
            return indent(program(forms, tag, (*answers, answer)), "  ")

        expr = request.expression
        if request.kind == "equal":
            return f"if {expr} then\n{child(True)}\nelse\n{child(False)}"
        head = f"let (s{i}, result{i}) := {expr}\nmatch result{i} with\n| .error e{i} =>\n{child('error')}"
        if request.kind == "head":
            return head + f"\n| .ok h{i} =>\n{child('ok')}"
        return (
            head
            + f"\n| .ok false =>\n{child('relevant')}\n| .ok true =>\n{child('strict')}"
        )
    require(state.index == len(answers), "unused branch outcome")
    if state.delegated is not None:
        require(result == "delegated-result", "discarded enter_heads result")
        return state.delegated
    tag, value = result
    if tag == "Err":
        return f"({state.current}, .error {value})"
    require(tag == "Ok" and value[0] == "complete", "unexpected comparison result")
    return f"({state.current}, .ok (ops.complete {str(value[1]).lower()}))"


def render(source, tag, forms):
    checked = {key: Graph(value) for key, value in forms.items()}
    signature_projection(checked["signature"])
    return source.replace("-- COMPILED", indent(program(checked, tag), "  "))


def mutations(forms):
    g = Graph(forms["resume"])
    calls = [pc for pc in sorted(g.normal) if " = head(" in g.blocks[pc][-1]]

    # Keep both physical calls. Replace the input read from the right field by
    # a read from the left field only for the second normalization.
    for pc in calls:
        field = [
            line
            for line in g.blocks[pc]
            if "typing::judgments::comparison::Terms).1: arena::Handle<term::Term>);"
            in line
        ]
        if field:
            site = only(field, "right subject at head call")
            start = f"    bb{pc}: {{\n"
            chunk = start + forms["resume"].split(start, 1)[1].split("\n    }", 1)[0]
            changed = chunk.replace(site, site.replace(").1: ", ").0: "))
            yield (
                "CompareRepeatedLeft",
                {**forms, "resume": replace_once(forms["resume"], chunk, changed)},
            )

    # Both calls return the correct heads. Discard the left head only when
    # constructing the pair for the delegated comparison.
    enter = g.find(" = enter_heads(")
    shape = only(
        (
            m.groups()
            for line in g.blocks[enter]
            if (
                m := re.search(
                    r"comparison::Terms \{ left: move (_\d+), right: move (_\d+) \};",
                    line,
                )
            )
        ),
        "enter_heads query",
    )
    original = f"comparison::Terms {{ left: move {shape[0]}, right: move {shape[1]} }}"
    altered = f"comparison::Terms {{ left: copy {shape[1]}, right: move {shape[1]} }}"
    yield (
        "CompareDroppedLeftHead",
        {**forms, "resume": replace_once(forms["resume"], original, altered)},
    )


def extraction(mir, typing, term):
    forms = bodies(mir)
    forms["strict"] = method(mir, r"term::<impl [^\n]+>::is_strict")
    work = variants(typing.replace("pub(super) enum Work", "enum Work"), "Work")
    sorts = variants(term.replace("pub enum Sort", "enum Sort"), "Sort")
    require(set(sorts) == {"Type", "Strict"}, "review additional sort kinds")
    require(
        region(function(mir, "expand_all"), State({"_1": "any ordinal"}), 0, {})
        is False,
        "ordinary query retained a declaration",
    )
    return forms, {
        "SharedSort": work.index("SharedSort"),
        **{k: sorts.index(k) for k in sorts},
    }


def check(lean, out, mir, typing, term, run_lean):
    here = Path(__file__).parent
    source = (here / "CompareProgram.lean.in").read_text(encoding="utf8")
    laws = (here / "CompareProtocol.lean").read_text(encoding="utf8")
    forms, tags = extraction(mir, typing, term)
    normal = render(source, tags, forms)
    run_lean(lean, out, "CompareProgram", normal)
    run_lean(lean, out, "CompareProtocol", laws)
    checked = []
    for name, changed in mutations(forms):
        altered = render(source, tags, changed)
        require(altered != normal, "insensitive to " + name)
        run_lean(
            lean,
            out,
            name,
            altered + "\n" + laws.removeprefix("import CompareProgram\n"),
            "unsolved goals",
        )
        checked.append(name)
    require(len(checked) == 2, "missing comparison mutation")
    return checked
