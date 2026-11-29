"""Verify function requests against the judgment parsed from the caller's key."""

from pathlib import Path

from soundness.driver_flow import application_substitution
from soundness.ground.driver import change_in_module, function_receiver
from soundness.importing import physical_receiver
from soundness.iota_family_type import physical_builder, physical_occurrence, physical_prefix
from soundness.levels.check_rust import replace_once
from soundness.typing import binder_results
from soundness.typing import physical as physical_leaves
from soundness.verus_run import verify_case

HERE = Path(__file__).parent


def attach(compiler, receiver):
    codec = physical_receiver.attach(compiler, receiver)
    _, code = function_receiver(compiler, codec)
    # These pre-existing entries construct a key from the caller's arena.
    # The raw-key observer below obtains the finite roots from the parser.
    for name in (
        "verify_product_request",
        "verify_application_request",
        "verify_lambda_request",
        "verify_direct_lambda",
    ):
        start = code.index("fn " + name + "(")
        end = code.index("    ensures ", start)
        contract = replace_once(
            code[start:end],
            "    requires ",
            "    requires wire_platform(),carrier_writable(&chosen.arena,&chosen.certificate),\n        ",
        )
        code = code[:start] + contract + code[end:]
    rules = (HERE / "physical_functions.rs.in").read_text(encoding="utf8")
    code = physical_builder.attach(code + "\nverus! {\n" + rules + "\n}\n", compiler)
    return binder_results.attach(physical_leaves.attach(code, compiler), compiler)


def check(verus, compiler, out, receiver):
    code = application_substitution.attach(attach(compiler, receiver), compiler)
    physical_receiver.check_projected(verus, out, code)
    application_substitution.controls(verus, compiler, out / "application-result", code)
    physical_builder.controls(verus,compiler,code,out/"recursor-builder")
    physical_leaves.check(verus, compiler, code, out / "ordinary-leaves")
    binder_results.controls(verus, compiler, code, out / "binder-results")
    physical_prefix.controls(verus, compiler, code, out / "native-block-prefix")
    physical_occurrence.controls(verus, compiler, code, out / "block-occurrence")
    switched = replace_once(
        code,
        "let wanted=parsed_judgment(d);",
        "let wanted=Judgment{expected:w.term,..parsed_judgment(d)};",
    )
    verify_case(
        verus, out, "read_witness_as_function_type", switched,
        "precondition not satisfied", function="read_function_request",
    )
    universal_controls(verus, out, code)


def universal_controls(verus, out, code):
    accepted_variable = change_in_module(
        code, "checked_abstraction",
        "if !equal{return Err(());}",
        "if !equal && !matches!(expected.row,Row::Complex(Extra::Variable(..))){return Err(());}",
    )
    verify_case(verus, out, "accept_body_at_bound_type", accepted_variable,
                "proves_row(term.row,expected.row)", module="checked_abstraction", function="check_scalar")
    literal_only = replace_once(code, "if observes_direct_target(p.shape) {",
                               "if !p.shape.sigma && matches!(p.shape.fiber,Fiber::Literal(_)) {")
    verify_case(verus, out, "skip_dependent_lambda_goal", literal_only,
                "!direct_target(product_shape(tree_at(&arena.terms,expected)).unwrap())",
                function="selected_context")
