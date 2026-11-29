"""Verify the physical application result for the operands selected by rustc."""

from pathlib import Path

from soundness.arena_tree.ordinary_readback import fragment
from soundness.driver_flow.application_values import routing
from soundness.driver_flow.mir import Graph, compile_mir, driver_body
from soundness.driver_flow.schedule import Schedule
from soundness.ground.declarations import KERNEL
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def module(roles):
    code = (HERE / "application_substitution.rs.in").read_text(encoding="utf8")
    fields = {
        "domain": "domain",
        "codomain": "codomain",
        "argument": "argument",
        "argumentType": "argument_type",
    }
    return (
        "\nmod application_result { use super::*;\n"
        + fragment()
        + "\n"
        + code.replace("@@BODY@@", fields[roles[0]]).replace(
            "@@ARG@@", fields[roles[1]]
        )
        + "\n}\n"
    )


def attach(program, compiler):
    typing, term = [
        (compiler / KERNEL / f).read_text(encoding="utf8")
        for f in ("typing.rs", "term.rs")
    ]
    s = Schedule(Graph(driver_body(compile_mir(compiler))), typing, term)
    roles, _ = routing(s)
    return program + module(roles)


def controls(verus, compiler, out, code):
    from soundness.levels.check_rust import replace_once

    changed = replace_once(
        code,
        "super::physical_remap::replace(s,q.codomain,0,q.argument)?",
        "super::physical_remap::replace(s,q.domain,0,q.argument)?",
    )
    verify_case(
        verus,
        out,
        "substitute_domain_for_fiber",
        changed,
        "precondition not satisfied",
        function="application_substitute",
        module="application_result",
    )
    result = run_example(compiler, out, "applied_result")
    if not {
        "Dependent application: 14 public receiver decisions matched.",
        "Application inference returned the supplied handle and refused the ill-typed argument.",
    } <= set(result.splitlines()):
        raise ValueError(result)
    (out / "applied_result.log").write_text(result, encoding="utf8")
