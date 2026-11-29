"""Check the compiled declaration loop and changes which should invalidate it."""

import re

from soundness.driver_flow.mir import compile_mir, only
from soundness.driver_flow.signature_loop import module
from soundness.driver_flow.signature_mir import function, require
from soundness.levels.check_rust import replace_once
from soundness.strengthening.grant_consistency_check import check_module


def edit_function(mir, name, edit):
    body = only(
        re.findall(
            r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.MULTILINE | re.DOTALL
        ),
        name,
    )
    return replace_once(mir, body, edit(body))


def call_arguments(body, name, reorder):
    pattern = r"(?m)^(\s*_\d+ = " + name + r"\()([^\n()]+)(\) ->)"
    match = only(re.finditer(pattern, body), "compiled call to " + name)
    args = match[2].split(", ")
    args = ", ".join(args[i] for i in reorder)
    return replace_once(body, match[0], match[1] + args + match[3])


def mutations(mir):
    yield (
        "SwappedDeclaredType",
        "check_type operands changed",
        edit_function(
            mir,
            "check_from::{closure#0}",
            lambda b: call_arguments(b, "check_type", (0, 1, 3, 2, 4)),
        ),
    )
    yield (
        "SkippedOrdinal",
        "wrong declaration increment",
        edit_function(
            mir,
            "check_from",
            lambda b: re.subn(
                r"(AddWithOverflow\(copy _\d+, const )1_usize", r"\g<1>2_usize", b
            )[0],
        ),
    )
    yield (
        "WrongExtensionStart",
        "wrong extend_signature entry",
        edit_function(
            mir,
            "extend_signature",
            lambda b: re.sub(
                r"( = check_from\((?:move _\d+, ){3})move _\d+",
                r"\g<1>const 0_usize",
                b,
            ),
        ),
    )


def forgotten_failure(mir):
    # Reroute just the failed body check to the same join as an absent body.
    # The extracted Lean action must now permit that failure.
    name = "check_from::{closure#0}"
    g = function(mir, name)
    call = g.find(" = check_type(")
    branch = only(g.targets(call), "body check residual")
    switch = only(g.targets(branch), "body verdict")
    option = g.find(" = discriminant(((*")
    line = g.blocks[switch][-1]
    old = g.edges[switch]["1"]
    skip = g.edges[option]["otherwise"]
    return edit_function(
        mir,
        name,
        lambda b: replace_once(
            b, line, replace_once(line, f"1: bb{old}", f"1: bb{skip}")
        ),
    )


def check(run, compiler, directory):
    src = (
        compiler
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/signature.rs"
    )
    require(
        re.search(
            r"pub enum DeclarationKind\s*\{\s*#\[default\]\s*Ordinary\s*,",
            src.read_text(encoding="utf8"),
        ),
        "review the ordinary declaration discriminant",
    )
    mir = compile_mir(compiler)
    program = module(mir)
    rc, log = run("SignatureProgram", program)
    if rc or "sorryAx" in log:
        raise RuntimeError(log)
    ns = "Omega.Strengthening.Runtime.SignatureLoop."
    usual = ("propext", "Classical.choice", "Quot.sound")
    reports = {
        "row_schedule": ("propext", "Quot.sound"),
        "accepted_at": ("propext", "Quot.sound"),
        "failure_position": ("propext",),
        "extend_accepted": ("propext",),
        "accepted_prefix_checks": usual,
        "check_signature_formed": usual,
        "extend_signature_formed": usual,
    }
    proof = check_module(
        run, "RuntimeSignatureLoop", {ns + k: v for k, v in reports.items()}, directory
    )
    check_module(
        run,
        "RuntimeSignatureLoopExample",
        {
            ns + "Example." + name: ("propext",)
            for name in (
                "definition_trace",
                "accepted_prefix_reused",
                "forward_reference_stops",
                "wrong_generation_stops",
            )
        },
        directory,
    )
    for label, reason, changed in mutations(mir):
        try:
            module(changed)
        except ValueError as error:
            if reason not in str(error):
                raise RuntimeError(
                    f"{label} failed for another reason: {error}"
                ) from error
        else:
            raise RuntimeError(f"{label} did not fail")
    mutant = module(forgotten_failure(mir))
    require(mutant != program, "ignored failure did not reach the generated traversal")
    joined = replace_once(proof, "import SignatureProgram", mutant)
    start = joined[: joined.index("theorem row_schedule ")].count("\n") + 1
    end = joined[: joined.index("inductive Outcome ")].count("\n") + 1
    status, report = run("IgnoredDefinitionFailure", joined)
    if not status or not any(f".lean:{i}:" in report for i in range(start, end)):
        raise RuntimeError(
            "Failed body check still satisfies the row schedule:\n" + report
        )
