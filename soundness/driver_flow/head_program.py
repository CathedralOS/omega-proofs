"""Extract one traversal step of the compiled ordinary head normalizer, including its loop destination."""

import re
from dataclasses import dataclass

from soundness.driver_flow import head_operands
from soundness.driver_flow.mir import only
from soundness.driver_flow.schedule import variants
from soundness.driver_flow.signature_mir import State, function, require, strip_outer

ORDINARY = ("Variable", "Sort", "Pi", "Lambda", "Apply", "Constant")
CASES = {
    "application": "Apply",
    "variable": "Variable",
    "sort": "Sort",
    "pi": "Pi",
    "lambda": "Lambda",
    "missing": "Constant",
    "opaque": "Constant",
    "delta": "Constant",
    "deltaBudget": "Constant",
    "deltaRemap": "Constant",
    "empty": None,
    "beta": "Lambda",
    "betaBudget": "Lambda",
    "neutral": None,
}
UNWIND = {"empty", "beta", "betaBudget", "neutral"}
EVENTS = ("push", "consume", "instantiate", "substitute", "replace")
EXITS = ("descend", "unwind", "returned", "refused")


def region(graph, state, start, boundaries):
    """Execute to the next loop head or a physical return. Re-entering any other block is a new loop."""
    pc = start
    seen = set()
    while not seen or pc not in boundaries:
        require(
            pc not in seen and pc not in graph.cleanup,
            "unexpected loop or cleanup in ordinary head reduction",
        )
        seen.add(pc)
        for line in graph.blocks[pc]:
            if line.startswith(("StorageLive(", "StorageDead(")) or line == "nop;":
                continue
            # Signatures of Fn methods contain their own arrow.
            command = (
                line.rsplit(" -> ", 1)[0]
                if line.endswith("];") or line.startswith("goto -> ")
                else line
            )
            command = command.removesuffix(";")
            if m := re.fullmatch(r"(_\d+) = (.+)", command):
                state.env[m[1]] = state.assignment(m[2])
            elif command.startswith("switchInt("):
                tag = str(int(state.value(command[10:-1])))
                pc = graph.edges[pc].get(tag, graph.edges[pc].get("otherwise"))
                require(pc is not None, "head dispatch lost a switch arm")
                break
            elif command == "return":
                return state.env["_0"]
            elif command.startswith("drop(") and hasattr(state, "drop_place"):
                state.drop_place(command[5:-1])
            elif command != "goto" and not re.fullmatch(r"drop\(_\d+\)", command):
                raise ValueError(f"unmodeled ordinary head MIR statement: {command}")
        else:
            pc = only(graph.targets(pc), "ordinary normalizer successor")
    return boundaries[pc]


@dataclass
class Layout:
    graph: object
    focus: object
    tags: list
    current: str
    frames: str
    descend: int
    unwind: int


def layout(mir, source):
    graph = function(mir, "weak_head_normalize_retaining")
    current = graph.binding("current")
    matches = [
        pc
        for pc in graph.normal
        if " = term::TermArena::get(" in graph.blocks[pc][-1]
        and graph.origin(
            only(
                re.findall(
                    r"::get\(move _\d+, (?:move|copy) (_\d+)\)", graph.blocks[pc][-1]
                ),
                "inspected handle",
            )
        )
        == current
    ]
    # The descent lookup is the one whose result is switched directly for Constant.
    descend = only(
        (
            pc
            for pc in matches
            if any(
                " = discriminant(" + graph.blocks[pc][-1].split(" = ")[0] + ");" in line
                for line in graph.blocks[graph.edges[pc]["return"]]
            )
        ),
        "normalizer descent header",
    )
    return Layout(
        graph,
        function(mir, "weak_head_focus"),
        variants(source.replace("pub enum Term {", "enum Term {"), "Term"),
        current,
        graph.binding("frames"),
        descend,
        only(
            (
                pc
                for pc in graph.normal
                if "Vec::<(Handle<Term>, usize)>::pop(" in graph.blocks[pc][-1]
                and any(
                    " = discriminant(" + graph.blocks[pc][-1].split(" = ")[0] + ");"
                    in line
                    for line in graph.blocks[graph.edges[pc]["return"]]
                )
            ),
            "unwind pop",
        ),
    )


class HeadState(State):
    def __init__(self, forms, case, tag, stack):
        super().__init__(
            {
                "_1": "arena",
                "_2": "signature",
                "_3": "input",
                "_4": "budget",
                "_5": "unretained",
            }
        )
        self.forms = forms
        self.case = case
        self.tag = tag
        self.env[forms.current] = "focus"
        self.env[forms.frames] = stack

    def value(self, text):
        expr = strip_outer(text.strip())
        if expr.startswith(("no_retag copy ", "copy ", "move ", "&", "*")):
            return super().value(expr)
        if re.fullmatch(r".+ as (Some|Break|Continue)", expr):
            return super().value(expr)
        if expr == "Option::<(Handle<Term>, usize)>::None":
            return ("None",)
        if m := re.fullmatch(r"(.+) as (Variable|Sort|Pi|Lambda|Apply|Constant)", expr):
            row = self.value(m[1])
            require(
                row[:2] == ("row", m[2]),
                "head MIR selected fields of another constructor",
            )
            return ("payload", *row[2:])
        if m := re.fullmatch(r"(.+)\.(\d+): (.+)", expr):
            obj = self.value(m[1])
            if isinstance(obj, tuple) and obj[0] == "pair":
                return obj[int(m[2]) + 1]
        return super().value(text)

    def assignment(self, rhs):
        if rhs.startswith("(") and rhs.endswith(")"):
            fields = rhs[1:-1].removesuffix(",").split(", ")
            if all(x.startswith(("move ", "copy ", "const ")) for x in fields):
                return ("pair", *(self.value(x) for x in fields))
        if rhs.startswith("CoreError::UnknownDeclaration {"):
            ordinal, length = re.fullmatch(
                r"CoreError::UnknownDeclaration \{ declaration: (.+?), signature_len: (.+?) \}",
                rhs,
            ).groups()
            require(
                (self.value(ordinal), self.value(length)) == ("ordinal", "length"),
                "reported another missing declaration",
            )
            return "unknown-declaration"
        if rhs.startswith("{closure@") and "{ declaration: " in rhs:
            cap = only(
                re.findall(r"declaration: (move _\d+)", rhs), "remap error capture"
            )
            require(self.value(cap) == "row", "remap error from another declaration")
            return "remap-error-closure"
        return super().assignment(rhs)

    def call(self, name, args):
        forms = self.forms
        if (
            name == "discriminant"
            and isinstance(args[0], tuple)
            and args[0][0] == "row"
        ):
            return forms.tags.index(args[0][1])
        if name in ("term::TermArena::get", "term::TermArena::node"):
            require(
                args[0] == "arena" and args[1] in {"parent", "focus"},
                "head normalizer inspected another handle",
            )
            tag = "Apply" if args[1] == "parent" else self.tag
            fields = {
                "Constant": ("ordinal", "levels"),
                "Lambda": ("domain", "body"),
                "Apply": ("function", "argument"),
            }
            return ("row", tag, *fields.get(tag, ()))
        if name == "weak_head_focus":
            prior = self.env
            self.env = {"_1": args[0]}
            try:
                return region(forms.focus, self, 0, {})
            finally:
                self.env = prior
        if name == "Option::<(Handle<Term>, usize)>::Some":
            return ("Some", args[0])
        if name == "Vec::<(Handle<Term>, usize)>::new":
            require(not args, "unexpected stack initialization")
            return "empty-stack"
        if name == "Vec::<(Handle<Term>, usize)>::push":
            require(
                args == (("place", forms.frames), ("pair", "focus", 0)),
                "descent saved a different parent or slot",
            )
            self.env[forms.frames] = ("pushed", self.env[forms.frames], "focus", 0)
            self.calls.append("push")
            return "unit"
        if name == "Vec::<(Handle<Term>, usize)>::pop":
            require(
                args == (("place", forms.frames),),
                "normalizer popped a different stack",
            )
            stack = self.env[forms.frames]
            if stack == "empty-stack":
                return ("None",)
            require(
                stack == ("pushed", "tail", "parent", 0),
                "popped past the segment boundary",
            )
            self.env[forms.frames] = "tail"
            return ("Some", ("pair", "parent", 0))
        if name in ("Signature::get", "Signature::get_recursor"):
            require(
                args == ("signature", "ordinal"), "looked up a different declaration"
            )
            return (
                ("None",)
                if name.endswith("recursor") or self.case == "missing"
                else ("Some", "row")
            )
        if name == "Signature::len":
            require(args == ("signature",), "wrong signature length")
            return "length"
        if name.endswith(" as Fn<(u32,)>>::call"):
            require(
                args == ("unretained", ("pair", "ordinal")),
                "retention selected another ordinal",
            )
            return False
        if name == "Budget::consume":
            require(args == ("budget",), "charged a different budget")
            self.calls.append("consume")
            return (
                ("Err", "budget-error")
                if self.case.endswith("Budget")
                else ("Ok", "unit")
            )
        if name == "<Vec<term::Level> as Deref>::deref":
            require(args == ("levels",), "different universe arguments")
            return "levels"
        if name == "instantiate_levels":
            require(
                args == ("arena", "body", "levels"),
                "instantiated different source or levels",
            )
            self.calls.append("instantiate")
            return (
                ("Err", "level-error")
                if self.case == "deltaRemap"
                else ("Ok", "remapped")
            )
        if name.startswith("Result::<") and "::map_err::<" in name:
            require(args[1] == "remap-error-closure", "remap changed error callback")
            return args[0]
        if name == "substitute":
            require(
                args == ("arena", "body", "argument"),
                "beta changed the lambda body or application argument",
            )
            self.calls.append("substitute")
            return "substituted"
        if name == "replace_head_focus":
            require(
                args == ("arena", "parent", 0, "focus"),
                "rebuild changed its parent, slot or focus",
            )
            self.calls.append("replace")
            return "rebuilt"
        return super().call(name, args)


def row(forms, case, tag):
    unwinding = case in UNWIND
    if case == "empty":
        stack = "empty-stack"
    elif unwinding:
        stack = ("pushed", "tail", "parent", 0)
    else:
        stack = "tail"
    state = HeadState(forms, case, tag, stack)
    state.body = case != "opaque"
    boundaries = {forms.descend: "descend", forms.unwind: "unwind"}
    exit_kind = region(
        forms.graph, state, forms.unwind if unwinding else forms.descend, boundaries
    )
    if isinstance(exit_kind, tuple):
        tag, value = exit_kind
        if tag == "Ok":
            require(value == "focus", "returned a different handle")
            exit_kind = "returned"
        else:
            expected = {
                "missing": "unknown-declaration",
                "betaBudget": "budget-error",
                "deltaBudget": "budget-error",
                "deltaRemap": "level-error",
            }
            require(
                tag == "Err" and value == expected.get(case),
                "wrong ordinary failure or recovery",
            )
            exit_kind = "refused"
    else:
        focus = {
            "application": "function",
            "delta": "remapped",
            "beta": "substituted",
            "neutral": "rebuilt",
        }.get(case, "focus")
        require(
            state.env[forms.current] == focus, "discarded the selected focus or child"
        )
        want = ("pushed", "tail", "focus", 0) if case == "application" else "tail"
        require(state.env[forms.frames] == want, "lost or duplicated a pending frame")
    return tuple(state.calls), exit_kind


def routes(mir, source):
    head_operands.check(mir)
    forms = layout(mir, source)
    init = HeadState(forms, "start", None, None)
    del init.env[forms.current], init.env[forms.frames]
    entry = region(
        forms.graph, init, 0, {forms.descend: "descend", forms.unwind: "unwind"}
    )
    require(
        (entry, init.env[forms.current], init.env[forms.frames], init.calls)
        == ("descend", "input", "empty-stack", []),
        "initial focus or stack changed",
    )
    result = {
        case: row(forms, case, tag) for case, tag in CASES.items() if case != "neutral"
    }
    neutral = {row(forms, "neutral", tag) for tag in ORDINARY if tag != "Lambda"}
    result["neutral"] = only(neutral, "ordinary neutral unwind rule")
    return result


def module(rows):
    lines = ["namespace Omega.DriverFlow.HeadProgram"]
    for name, names in (("Case", CASES), ("Event", EVENTS), ("Exit", EXITS)):
        lines.append(
            f"inductive {name} | " + " | ".join(names) + " deriving DecidableEq, Repr"
        )
    lines.append("def route : Case → List Event × Exit")
    for case, (events, dest) in rows.items():
        lines.append(
            f"  | .{case} => ([" + ", ".join("." + x for x in events) + f"], .{dest})"
        )
    return "\n".join([*lines, "end Omega.DriverFlow.HeadProgram", ""])


def redirect_beta(mir, forms):
    from soundness.driver_flow.signature_check import edit_function

    graph = forms.graph
    site = graph.find(" = substitute(")
    wrote = graph.edges[site]["return"]
    jump = graph.blocks[wrote][-1]
    require(jump.startswith("goto -> bb"), "beta has a new successful continuation")

    def edit(body):
        label = f"    bb{wrote}: {{\n"
        start = body.index(label) + len(label)
        end = body.index("\n    }", start)
        target = f"goto -> bb{forms.unwind};"
        require(
            jump in body[start:end] and jump != target, "unchanged beta destination"
        )
        return body[:start] + body[start:end].replace(jump, target) + body[end:]

    return edit_function(mir, "weak_head_normalize_retaining", edit)


def check(lean, out, mir, term, run_lean):
    from pathlib import Path

    from soundness.driver_flow.signature_check import edit_function
    from soundness.levels.check_rust import replace_once

    normal = routes(mir, term)
    run_lean(lean, out, "HeadProgram", module(normal))
    proof = Path(__file__).with_name("HeadProtocol.lean").read_text(encoding="utf8")
    log = run_lean(lean, out, "HeadProtocol", proof)
    require(
        "'Omega.DriverFlow.HeadProgram.checked_routes' depends on axioms: [propext]"
        in log
        or "'Omega.DriverFlow.HeadProgram.checked_routes' does not depend on any axioms"
        in log,
        "unexpected ordinary head protocol axioms",
    )

    # Leave beta's operands and physical operation intact. Changing only its
    # backedge must break the protocol that distinguishes descent from unwind.
    different = routes(redirect_beta(mir, layout(mir, term)), term)
    require(
        different == {**normal, "beta": (("consume", "substitute"), "unwind")}
        and different != normal,
        "lost sensitivity to beta's loop destination",
    )
    run_lean(
        lean,
        out,
        "HeadBetaUnwind",
        module(different) + "\n" + proof.removeprefix("import HeadProgram\n"),
        "Tactic `rfl` failed",
    )

    def wrong_child(body):
        return replace_once(body, " as Apply).0:", " as Apply).1:")

    try:
        routes(edit_function(mir, "weak_head_focus", wrong_child), term)
    except ValueError as exc:
        if "discarded the selected focus or child" not in str(exc):
            raise
    else:
        raise ValueError("application descended into its argument")
    return normal
