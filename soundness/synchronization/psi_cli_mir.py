"""Reproduce the checked-in Rust control input from compiler-emitted MIR.

Use rustc 1.100.1 and the pinned Omega sources. This exporter records
terminators, never successor sets, cuts, paths or an admission decision.
From omega-proofs, run python3 -B -m soundness.synchronization.psi_cli_mir
OMEGA_BIN.mir TERMINAL_RUNTIME.mir. Do not supply the omega library MIR.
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
}
FUNCTION = re.compile(r"^fn ([^\n(]+)\([^\n]*\{\n.*?^}\n", re.M | re.S)
BLOCK = re.compile(r"^    bb([0-9]+)(?: \(cleanup\))?: \{\n(.*?)^    }\n", re.M | re.S)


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
    for name in required:
        body = selected[name]
        label = name.replace(SERIAL, "serial::")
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


def render(app, host):
    return "\n".join([*export(app, APPLICATION), *export(host, RUNTIME)]) + "\n"


if __name__ == "__main__":
    application, runtime = (Path(s) for s in sys.argv[1:])
    result = render(application, runtime)
    if result.encode() != INPUT.read_bytes():
        raise SystemExit("Review changed Rust control flow")
    print(f"Matched {len(APPLICATION) + len(RUNTIME)} complete MIR function digests and all terminators.")
