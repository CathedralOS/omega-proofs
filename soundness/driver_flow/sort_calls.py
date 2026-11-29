"""Extract the operands and outcomes of infer_sort and inferred_sort from Rust MIR."""

import re
from itertools import product

from soundness.driver_flow import head_operands
from soundness.driver_flow.mir import Graph
from soundness.driver_flow.schedule import variants
from soundness.driver_flow.signature_mir import (
    State,
    execute,
    function,
    require,
    strip_outer,
)
from soundness.typing.compiled_leaf import function as named_method


class SortState(State):
    def __init__(self, forms, infer_ok, normalize_ok, head_tag):
        super().__init__(
            {"_1": "arena", "_2": "context", "_3": "subject", "_4": "budget"}
        )
        self.forms = forms
        self.infer_ok = infer_ok
        self.normalize_ok = normalize_ok
        self.head_tag = head_tag

    def value(self, expr):
        if m := re.fullmatch(r"(.+) as Sort", strip_outer(expr)):
            require(
                self.value(m[1]) == ("head-row", "Sort"),
                "selected a sort field of a different row",
            )
            return ("payload", "returned-sort")
        return super().value(expr)

    def assignment(self, rhs):
        if m := re.fullmatch(
            r"CoreError::NotASort \{ term: (.*?), actual_type: (.*?) \}", rhs
        ):
            return ("not-sort", self.value(m[1]), self.value(m[2]))
        return super().assignment(rhs)

    def call(self, name, args):
        if name == "infer_type":
            require(
                args == ("arena", "context", "subject", "budget"),
                "inferred another subject or context",
            )
            self.calls.append("infer")
            return ("Ok", "inferred") if self.infer_ok else ("Err", "inference-error")
        if name == "inferred_sort":
            require(
                args == ("arena", "context", "subject", "inferred", "budget"),
                "did not normalize the inferred type handle",
            )
            # The nested call has its own MIR temporaries and the same borrowed arena and budget.
            outer = self.env
            self.env = {f"_{i}": v for i, v in enumerate(args, 1)}
            try:
                return execute(self.forms["inferred_sort"], self)
            finally:
                self.env = outer
        if name == "typing::Context::signature":
            require(args == ("context",), "wrong inference context")
            return "prefix"
        if name == "weak_head_normalize":
            require(
                args == ("arena", "prefix", "inferred", "budget"),
                "wrong input to weak-head normalization",
            )
            self.calls.append("normalize")
            return (
                ("Ok", "normalized")
                if self.normalize_ok
                else ("Err", "reduction-error")
            )
        if name == "term::TermArena::get":
            require(
                args == ("arena", "normalized"),
                "read another row instead of the normalized type",
            )
            self.calls.append("inspect")
            return ("head-row", self.head_tag)
        if name == "discriminant" and args[0][0] == "head-row":
            return self.forms["tags"].index(args[0][1])
        return super().call(name, args)


def module(mir, source):
    tags = variants(source.replace("pub enum Term {", "enum Term {"), "Term")
    forms = {name: function(mir, name) for name in ("infer_sort", "inferred_sort")}
    forms["tags"] = tags
    getter = Graph(named_method(mir, r"typing::<impl [^\n]+>::signature"))
    ctx = ("typing::Context", "bindings", "arity", "prefix")
    require(execute(getter, State({"_1": ctx})) == "prefix", "wrong signature accessor")
    rules = {}
    for inferred, normalized, tag in product((False, True), (False, True), tags):
        state = SortState(forms, inferred, normalized, tag)
        result = execute(forms["infer_sort"], state)
        if result == ("Ok", "returned-sort"):
            route = "returned"
        elif result == ("Err", "inference-error"):
            route = "inferFailed"
        elif result == ("Err", "reduction-error"):
            route = "normalizeFailed"
        elif result == ("Err", ("not-sort", "subject", "normalized")):
            route = "notSort"
        else:
            raise ValueError(f"Unexpected infer_sort result {result}")
        key = (inferred, normalized, tag == "Sort")
        value = (state.calls, route)
        require(
            rules.setdefault(key, value) == value,
            "non-sort variants have different traces",
        )
    lines = [
        "namespace Omega.Strengthening.Runtime.SortProgram",
        "inductive Call | infer | normalize | inspect deriving DecidableEq",
        "inductive Result | inferFailed | normalizeFailed | notSort | returned deriving DecidableEq",
        "def route : Bool → Bool → Bool → List Call × Result",
    ]
    for key, (calls, route) in sorted(rules.items()):
        args = ", ".join(str(k).lower() for k in key)
        flow = ", ".join("." + c for c in calls)
        lines.append(f"  | {args} => ([{flow}], .{route})")
    return "\n".join([*lines, "end Omega.Strengthening.Runtime.SortProgram", ""])


def check(run, compiler, directory, mir):
    from soundness.driver_flow.signature_check import call_arguments, edit_function
    from soundness.levels.check_rust import replace_once
    from soundness.strengthening.grant_consistency_check import check_module

    term = (
        compiler
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/term.rs"
    ).read_text(encoding="utf8")
    head_operands.check(mir)
    wrong_beta = edit_function(
        mir,
        "weak_head_normalize_retaining",
        lambda b: call_arguments(b, "substitute", (0, 1, 1)),
    )
    try:
        head_operands.check(wrong_beta)
    except ValueError as exc:
        if "application's argument" not in str(exc):
            raise
    else:
        raise RuntimeError("beta accepted the lambda body as its argument")
    def wrong_delta_focus(body):
        # Both are real physical handles. Replace the successful remap payload
        # with the normalizer's original subject while leaving its error arm intact.
        start = body.index(" = instantiate_levels(")
        end = body.index("::from_residual(", start)
        changed, count = re.subn(r"= copy \(\(_\d+ as Continue\)\.0: arena::Handle<term::Term>\);",
                                 "= copy _3;", body[start:end])
        require(count == 1, "expected exactly one delta continuation")
        return body[:start] + changed + body[end:]

    try:
        head_operands.check(edit_function(mir, "weak_head_normalize_retaining", wrong_delta_focus))
    except ValueError as exc:
        if "discarded the successful body handle" not in str(exc):
            raise
    else:
        raise RuntimeError("delta accepted the original query as its new focus")
    program = module(mir, term)
    code, log = run("SortProgram", program)
    if code or "sorryAx" in log:
        raise RuntimeError(log)
    usual = ("propext", "Classical.choice", "Quot.sound")
    ns = "Omega.Strengthening.Runtime."
    reduction = check_module(
        run,
        "RuntimeHeadReduction",
        {ns + "HeadReduction." + name: usual for name in ("returns_steps", "sort_checked", "exposure", "agreement")},
        directory,
    )
    check_module(
        run,
        "RuntimeSortCallback",
        {
            ns + "SortCallback.compiled_route": (),
            ns + "SortCallback.schedule": ("propext", "Quot.sound"),
            ns + "SortCallback.returns": ("propext", "Quot.sound"),
            ns + "SortCallback.signature_calls": usual,
        },
        directory,
    )
    # Both alternate operands are in scope and have the same Rust handle type.
    for label, pattern, replacement, reason in (
        (
            "normalize the subject",
            r"( = weak_head_normalize\(move _\d+, move _\d+, )move _\d+",
            r"\g<1>copy _3",
            "wrong input to weak-head",
        ),
        (
            "read the unreduced type",
            r"( = term::TermArena::get\(move _\d+, )move _\d+",
            r"\g<1>copy _4",
            "instead of the normalized type",
        ),
    ):

        def changed(body, pattern=pattern, replacement=replacement, label=label):
            updated, count = re.subn(pattern, replacement, body)
            require(count == 1, "cannot change " + label)
            return updated

        try:
            module(edit_function(mir, "inferred_sort", changed), term)
        except ValueError as exc:
            if reason not in str(exc):
                raise RuntimeError(f"{label}: {exc}") from exc
        else:
            raise RuntimeError("unexpectedly certified " + label)
    wrong = replace_once(
        reduction,
        "PhysicalReplace read body arg out →",
        "PhysicalReplace read body body out →",
    )
    start = wrong[: wrong.index("private theorem move_steps ")].count("\n") + 1
    stop = wrong.find(
        "\nprivate theorem ", wrong.index("private theorem move_steps ") + 1
    )
    require(stop > 0, "missing next head-reduction theorem")
    end = wrong[:stop].count("\n") + 1
    status, report = run("SubstituteBodyForArgument", wrong)
    if not status or not any(f".lean:{i}:" in report for i in range(start, end)):
        raise RuntimeError(
            "incorrect argument still justified head reduction:\n" + report
        )
