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


def module(roles, beta=('body', 'argument')):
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
        ).replace("@@BETA_BODY@@", beta[0]).replace("@@BETA_ARG@@", beta[1])
        + "\n" + (HERE / "variable_result.rs.in").read_text(encoding="utf8")
        + "\n}\n"
    )


def attach(program, compiler):
    typing, term = [
        (compiler / KERNEL / f).read_text(encoding="utf8")
        for f in ("typing.rs", "term.rs")
    ]
    from soundness.driver_flow import head_operands
    from soundness.ground.product_frames import exact

    mir = compile_mir(compiler)
    head_operands.check(mir)
    exact((compiler / KERNEL / 'substitution.rs').read_text(encoding='utf8'),
          'remap(arena, body, 0, Remapping::Substitute { argument })')
    s = Schedule(Graph(driver_body(mir)), typing, term)
    roles, _ = routing(s)
    return program + module(roles)


def controls(verus, compiler, out, code):
    from soundness.levels.check_rust import replace_once

    changed = replace_once(
        code,
        "ordinary_substitute(s,q.codomain,q.argument)",
        "ordinary_substitute(s,q.domain,q.argument)",
    )
    verify_case(
        verus,
        out,
        "substitute_domain_for_fiber",
        changed,
        "postcondition not satisfied",
        function="application_substitute",
        module="application_result",
    )
    wrong_beta = replace_once(code, "let h=ordinary_substitute(s,body,argument)?;",
                              "let h=ordinary_substitute(s,body,body)?;")
    verify_case(verus, out, "beta_substitutes_body_as_argument", wrong_beta, "postcondition not satisfied",
                function="beta_substitute", module="application_result")
    result = run_example(compiler, out, "applied_result")
    if not {
        "Dependent application: 14 public receiver decisions matched.",
        "Application inference returned the supplied handle and refused the ill-typed argument.",
    } <= set(result.splitlines()):
        raise ValueError(result)
    (out / "applied_result.log").write_text(result, encoding="utf8")
