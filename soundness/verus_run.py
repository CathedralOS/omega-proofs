"""Verify an extracted Rust program and retain the actual verifier decision."""

from pathlib import Path
import re
import subprocess


def verify_case(
    verus,
    directory: Path,
    name,
    code,
    expected_failure=None,
    *,
    function=None,
    module=None,
):
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / (name + ".rs")
    source.write_text(code, encoding="utf-8")
    flags = []
    suffix = ""
    if function is not None:
        if expected_failure is None:
            raise ValueError("Positive cases must verify the complete module")
        flags = ["--verify-only-module", module] if module else ["--verify-root"]
        flags += ["--verify-function", function]
        suffix = re.escape(" (partial verification with `--verify-*`)")
    result = subprocess.run(
        [verus, "--crate-type=lib", *flags, source], capture_output=True, text=True
    )
    report = result.stdout + result.stderr
    (directory / (name + ".log")).write_text(report, encoding="utf-8")
    counts = re.search(
        r"^verification results:: (\d+) verified, (\d+) errors" + suffix + "$",
        report,
        re.MULTILINE,
    )
    if not counts:
        raise RuntimeError(f"Expected a completed verification of {name}:\n{report}")
    if expected_failure is None:
        if result.returncode or int(counts[1]) == 0 or int(counts[2]):
            raise RuntimeError(report)
    elif (
        result.returncode == 0 or int(counts[2]) != 1 or expected_failure not in report
    ):
        raise RuntimeError(f"Expected {name} to fail at {expected_failure}:\n{report}")
