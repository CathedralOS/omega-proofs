"""Verify function requests against the judgment parsed from the caller's key."""

from pathlib import Path

from soundness.ground.driver import function_receiver
from soundness.importing import physical_receiver
from soundness.levels.check_rust import replace_once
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
    return code + "\nverus! {\n" + rules + "\n}\n"


def check(verus, compiler, out, receiver):
    code = attach(compiler, receiver)
    physical_receiver.check_projected(verus, out, code)
    switched = replace_once(
        code,
        "let wanted=parsed_judgment(d);",
        "let wanted=Judgment{expected:w.term,..parsed_judgment(d)};",
    )
    verify_case(
        verus, out, "read_witness_as_function_type", switched,
        "precondition not satisfied", function="read_function_request",
    )
