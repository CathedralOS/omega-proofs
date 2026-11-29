"""Read the public inference split and the operands of fresh judgment calls from MIR."""

import re

from soundness.driver_flow.mir import only
from soundness.driver_flow.schedule import variants
from soundness.driver_flow.signature_check import call_arguments, edit_function
from soundness.driver_flow.signature_mir import State, execute, function, require
from soundness.ground.declarations import KERNEL
from soundness.strengthening.grant_consistency_check import (
    check_module,
    reject_in_theorem,
)
from soundness.typing.compiled_leaf import arguments, call


class PublicEntry(State):
    def __init__(self, tag, ok):
        super().__init__(
            {"_1": "arena", "_2": "context", "_3": "subject", "_4": "budget"}
        )
        self.tag = tag
        self.ok = ok

    def call(self, name, args):
        if name == "term::TermArena::get":
            require(
                args == ("arena", "subject"),
                "public inference read a different subject",
            )
            return ("node", self.tag)
        if name == "discriminant":
            require(
                args == (("node", self.tag),), "public inference classified another row"
            )
            return self.tag
        if name == "infer_leaf_type":
            require(
                args == ("arena", "context", ("node", self.tag)),
                "incorrect leaf operands",
            )
            operation = "direct"
        elif name == "judgments::infer":
            require(
                args == ("arena", "context", "subject", "budget"),
                "incorrect scheduled operands",
            )
            operation = "scheduled"
        else:
            return super().call(name, args)
        self.calls.append(operation)
        return (operation, self.ok)


def check_wrappers(mir):
    wrapper = function(mir, "check_type")
    entry = call(wrapper, "check")
    require(
        entry[1] == "_0"
        and arguments(wrapper, entry) == ("_1", "_2", "_3", "_4", "_5"),
        "public check changed the witness or expected handle",
    )
    for name, final, operation, expected in (
        (
            "judgments::infer",
            "inferred",
            r"Operation::<'_>::Infer\(move (_\d+)\)",
            ("_3",),
        ),
        (
            "check",
            "checked",
            r"Operation::<'_>::Check \{ term: move (_\d+), expected: move (_\d+) \}",
            ("_3", "_4"),
        ),
    ):
        graph = function(mir, name)
        invocation = call(graph, "drive")
        arena, ctx, op, budget = arguments(graph, invocation)
        fields = re.fullmatch(operation, op)
        require(
            fields
            and tuple(graph.origin(f) for f in fields.groups()) == expected
            and (arena, ctx, budget)
            == ("_1", "_2", "_4" if final == "inferred" else "_5"),
            "fresh judgment changed the submitted operands",
        )
        returned = only(
            (
                line
                for pc in graph.normal
                for line in graph.blocks[pc]
                if line.startswith("_0 = ")
            ),
            "public judgment result",
        )
        require(
            returned.startswith("_0 = Result::<JudgmentValue, CoreError>::map::<")
            and f">(move {invocation[1]}, JudgmentValue::require_{final})" in returned,
            "fresh judgment changed the returned value",
        )
    drive = function(mir, "drive")
    fresh = call(drive, "InferredTypes::under")
    entry = call(drive, "drive_in_context")
    arena, ctx, op, budget, table = arguments(drive, entry)
    require(
        entry[1] == "_0"
        and (arena, ctx, op, budget) == ("_1", "_2", "_3", "_4")
        and table == drive.origin(fresh[1])
        and arguments(drive, fresh) == ("_2",),
        "ordinary judgment did not start from its own inference table",
    )


def module(mir, term):
    check_wrappers(mir)
    graph = function(mir, "infer_type")
    tags = variants(term.replace("pub enum Term {", "enum Term {"), "Term")
    routes = {}
    for i, tag in enumerate(tags):
        for ok in (True, False):
            state = PublicEntry(i, ok)
            result = execute(graph, state)
            route = only(state.calls, "one public inference call")
            require(result == (route, ok), "public inference changed its result")
            require(
                routes.setdefault(tag, route) == route,
                "dispatch depended on the result",
            )
    ordinary = {
        "Variable": "variable _",
        "Constant": "constant _",
        "Sort": "sort _",
        "Pi": "pi ..",
        "Lambda": "lambda ..",
        "Apply": "apply ..",
    }
    lines = [f"  | .{pattern} => .{routes[tag]}" for tag, pattern in ordinary.items()]
    return (
        "import RuntimeArena\nnamespace Omega.Strengthening.Runtime.PublicEntry\n"
        "open ArenaGrants\ninductive Route | direct | scheduled deriving DecidableEq\n"
        "def route : TermRow Key → Route\n"
        + "\n".join(lines)
        + "\nend Omega.Strengthening.Runtime.PublicEntry\n"
    )


def check(run, compiler, directory, mir):
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    status, report = run("SignatureEntries", module(mir, term))
    if status or "sorryAx" in report:
        raise RuntimeError(report)
    swapped = edit_function(
        mir, "check_type", lambda body: call_arguments(body, "check", (0, 1, 3, 2, 4))
    )
    try:
        check_wrappers(swapped)
    except ValueError as error:
        if "public check changed the witness or expected handle" not in str(error):
            raise
    else:
        raise RuntimeError(
            "The public check accepted exchanged witness and goal operands"
        )
    ns = "Omega.Strengthening.Runtime.SignatureInvocations."
    usual = ("propext", "Classical.choice", "Quot.sound")
    proof = check_module(
        run,
        "SignatureInvocations",
        {
            ns + "public_routes": ("propext",),
            **{
                ns + name: usual
                for name in (
                    "leaf_return",
                    "leaf_miss_then_hit",
                    "inferred_type",
                    "body_checked",
                    "public_inference",
                    "signature_formed",
                    "authorized",
                    "authorized_logged",
                    "physical_effects",
                    "formed_body_checked",
                    "formed_signature",
                    "authorized_formed",
                )
            },
        },
        directory,
    )
    reject_in_theorem(
        run,
        proof,
        "ReturnHitSubject",
        "⟨.inferred out,[],table⟩ []",
        "⟨.inferred b.term,[],table⟩ []",
        "leaf_miss_then_hit",
    )
    reject_in_theorem(
        run,
        proof,
        "UseWitnessAsItsOwnGoal",
        "BodyRun read pre v ds ops B w goal",
        "BodyRun read pre v ds ops B w w",
        "body_checked",
    )
    reject_in_theorem(
        run,
        proof,
        "AuthorizeWitnessAsItsOwnGoal",
        "actual 0 ids[h.val] ids[e.val] start",
        "actual 0 ids[h.val] ids[h.val] start",
        "authorized_formed",
    )
    reject_in_theorem(
        run,
        proof,
        "ReadInferenceSubjectAsResult",
        "⟨0,.empty⟩ h out :=",
        "⟨0,.empty⟩ h h :=",
        "public_inference",
    )
