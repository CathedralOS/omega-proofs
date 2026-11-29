"""Require the typing proof to detect wrong operands in the compiled ordinary check."""

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MUTATIONS = (
    ("CompareAnnotationToItself", "ops.compare state h9 a2 a4 h7", "ops.compare state h9 a2 a2 h7"),
    ("CheckAnnotationAsLambdaBody", "child (ctx ++ [a2]) b2 b4 state", "child (ctx ++ [a2]) a2 b4 state"),
    ("InvertOrdinaryComparison", "if h5 then", "if !h5 then"),
)


def check(run, generated_program):
    """Use the exact CheckFormed.lean text generated from this revision's MIR."""
    protocol = (HERE / "check_formed_protocol.lean").read_text(encoding="utf-8-sig")
    semantic = (HERE.parent / "inference_cache" / "CheckFormedSound.lean").read_text(encoding="utf8")
    # Compile each alternative as one private namespace. This keeps the passing
    # .olean available to later checks and re-elaborates the protocol on each edit.
    imports = [line for line in semantic.splitlines() if line.startswith("import ")]
    prelude = "\n".join(line for line in imports if line != "import CheckFormedProtocol")
    protocol = protocol.removeprefix("import CheckFormed\n")
    proof = "\n".join(line for line in semantic.splitlines() if line not in imports)
    for label, original, wrong in MUTATIONS:
        if generated_program.count(original) != 1:
            raise ValueError(f"expected one {label} operand in the extracted checker")
        body = generated_program.replace(original, wrong)
        code = "\n".join((prelude, body, protocol, proof)).replace(
            "Omega.DriverFlow.CheckFormed", "Omega.DriverFlow." + label
        ).replace("Omega.Strengthening.Runtime.CheckFormedSound", "Omega.Strengthening.Runtime." + label)
        lines = code.splitlines()
        start = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem checked "))
        stop = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem checked_terms "))
        status, report = run(label, code)
        errors = [int(line) for line in re.findall(rf"(?m)^{label}\.lean:(\d+):\d+: error", report)]
        if not status or not errors or not all(start <= i < stop for i in errors):
            raise RuntimeError(f"{label} must fail in the semantic check theorem:\n{report}")
