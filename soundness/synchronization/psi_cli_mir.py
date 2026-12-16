"""Reproduce the checked-in Rust control input from compiler-emitted MIR.

Use rustc 1.100.1 and the pinned Omega sources. This exporter records
terminators, never successor sets, cuts, paths or an admission decision.
From omega-proofs, run python3 -B -m soundness.synchronization.psi_cli_mir
OMEGA_BIN.mir TERMINAL_RUNTIME.mir COMPILER.mir ADMISSION.mir SELECTIONS.mir
TERMINAL_INTERPRETER.mir. Use the binary target of omega.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

INPUT = Path(__file__).with_name("PSISYNC-CLI-MIR.tsv")
APPLICATION = (
    "commands::run::run", "execute_prepared_project", "psi_cases", "psi::execute",
    "contained::execute",
)
SERIAL = ("serial::<impl at source-rust/subsystems/interpreter/host/src/execution/"
          "serial.rs:432:1: 432:52>::")
RUNTIME = (
    "retained_image::execute", "retained_image::execute_sliced",
    "retained_image::execute_streaming", "execute_profiled",
    "execute", "execute_sliced", "execute_streaming",
    "execute_installed", "execute_installed_streaming",
    "execute_installed_mode", "execute_installed_with_analysis_mode",
    SERIAL + "prepare", SERIAL + "invoke",
)
HOST = ("execution::<impl at source-rust/subsystems/interpreter/host/src/execution/"
        "execution.rs:670:1: 670:47>::")
VM = ("program::execution::<impl at source-rust/subsystems/interpreter/embedding/"
      "program/execution.rs:14:1: 14:43>::")
PRODUCTION = (
    ("compilation::compile", "saved_program::prepare"),
    ("compile_with_timings",),
    ("plan_identified_target_execution",),
    ("close_roots_with_analyses",),
    (HOST + "admit_runtime_supplies", HOST + "prepare_internal"),
    (VM + "admit_runtime_supplies",),
)
# Include local statements for the request, result, argument and owner
# transfers as well as the terminators. Every body is pinned in full.
TRANSFERS = {
    "commands::run::run": {11, 12, 29, 33},
    "psi::execute": {17, 27, 28, 29, 30},
    "contained::execute": {22},
    "execute_installed_mode": {1, 2, 3, 5, 8, 14, 17},
    "execute_installed_with_analysis_mode": {190, 203, 204, 205, 217},
    SERIAL + "prepare": set(range(47)),
    SERIAL + "invoke": {0},
    "compilation::compile": {18, 19, 22, 25, 26, 30, 107, 108, 112, 117},
    "saved_program::prepare": {19, 20, 25, 26},
    "compile_with_timings": {32, 33, 36, 37},
    "plan_identified_target_execution": {12, 13, 25, 26, 41, 42, 45},
    "close_roots_with_analyses": {102, 103, 184, 185, 189, 190},
    HOST + "admit_runtime_supplies": {4, 6},
    HOST + "prepare_internal": {27, 28, 29, 37, 78},
    VM + "admit_runtime_supplies": {0, 1, 3, 4, 74},
}
FUNCTION = re.compile(r"^fn ([^\n(]+)\([^\n]*\{\n.*?^}\n", re.M | re.S)
BLOCK = re.compile(r"^    bb([0-9]+)(?: \(cleanup\))?: \{\n(.*?)^    }\n", re.M | re.S)


# Check the two whole MIR inputs before discarding unselected functions.
# A new entry, an indirect use of invoke or an extra owner requires review.
# The prepared test-cohort API is separate and cannot be an ordinary root.
APP_USE = re.compile(
    r"\b(?:TerminalInstance|PreparedCohortSession|invoke|execute_entry|execute_installed\w*|"
    r"execute_prepared(?:_sliced|_cohort_entry)?|execute_profiled)\b|terminal_runtime::(?:retained_image::)?execute\w*"
)
HOST_USE = re.compile(r"\binvoke\b|serial::Invocation[^\n]*(?:\{ instance:|::prepare\()")


def check_uses(text, selected, expression, count):
    all_uses = [line for line in text.splitlines() if expression.search(line)]
    included = [line for body in selected.values() for line in body.splitlines() if expression.search(line)]
    if len(included) != count or sorted(all_uses) != sorted(included):
        raise ValueError("Rust guest entry or invocation outside the reviewed MIR directory")


def export(path, required):
    text = path.read_bytes().decode("utf-8").replace("\r\n", "\n")
    if not text.startswith("// WARNING: This output format is intended for human consumers only"):
        raise ValueError("Expected compiler-emitted textual MIR")
    selected = {}
    for function in FUNCTION.finditer(text):
        name = function[1]
        if name in required:
            if name in selected:
                raise ValueError(f"Duplicate MIR body {name}")
            selected[name] = function[0]
    if required == APPLICATION:
        check_uses(text, selected, APP_USE, 4)
    if required == RUNTIME:
        check_uses(text, selected, HOST_USE, 5)
    for name in required:
        body = selected[name]
        label = name.replace(SERIAL, "serial::").replace(HOST, "host::").replace(VM, "vm::")
        yield f"fn\t{label}\t{sha256(body.encode()).hexdigest()}"
        blocks = list(BLOCK.finditer(body))
        if (not blocks or len(blocks) != len(re.findall(r"^    bb", body, re.M))
                or [int(b[1]) for b in blocks] != list(range(len(blocks)))):
            raise ValueError(f"Invalid basic block directory in {name}")
        for index, block in enumerate(blocks):
            lines = [s.strip() for s in block[2].splitlines() if s.strip()]
            terminator = lines.pop()
            if index in TRANSFERS.get(name, ()):
                for line in lines:
                    if not line.startswith(("StorageLive(", "StorageDead(")):
                        yield f"let\t{index}\t{line}"
            yield f"bb\t{index}\t{terminator}"


def render(app, host, compiler, planning, logical, interpreter):
    rows = [*export(app, APPLICATION), *export(host, RUNTIME)]
    sources = app, compiler, planning, logical, host, interpreter
    for crate, names in zip(sources, PRODUCTION, strict=True):
        rows.extend(export(crate, names))
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    result = render(*(Path(s) for s in sys.argv[1:]))
    if result.encode() != INPUT.read_bytes():
        raise SystemExit("Review changed Rust control flow")
    print(f"Matched {len(APPLICATION) + len(RUNTIME) + sum(map(len, PRODUCTION))} complete MIR function digests and all terminators.")
