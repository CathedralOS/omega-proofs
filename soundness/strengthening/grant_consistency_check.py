"""Check the ordinary grant theorem together with the ranked universe model."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
THEOREMS = (
    "Omega.Consistency.no_universal_element",
    "Omega.Strengthening.GlobalTerms.convertible_grants_have_no_assignment",
    "Omega.Strengthening.GlobalTerms.completed_convertible_needs_grant",
    "Omega.Strengthening.GlobalTerms.ordinary_bottom_needs_opaque",
    "Omega.Strengthening.GlobalTerms.completed_bottom_needs_grant",
    "Omega.Strengthening.GlobalTerms.bottom_grants_have_no_assignment",
)


def check_proof(lean, out, module_dirs):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean commit {LEAN_COMMIT}")
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (out, *module_dirs)),
    )

    def run(name, text):
        (out / (name + ".lean")).write_text(text, encoding="utf8")
        compiled = ("GrantConsistency", "StoredGraph", "Table", "Framing", "OrdinaryWire")
        artifact = ["-o", name + ".olean"] if name in compiled else []
        result = subprocess.run(
            [lean, "-DwarningAsError=true", *artifact, name + ".lean"],
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf8",
            check=False,
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf8")
        return result.returncode, report

    source = (HERE / "GrantConsistency.lean").read_text(encoding="utf8")
    status, report = run("GrantConsistency", source)
    if status or "sorryAx" in report:
        raise RuntimeError(report)
    for theorem in THEOREMS:
        lists = re.findall(
            rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$",
            report,
            re.MULTILINE,
        )
        expected = ("propext", "Classical.choice", "Quot.sound")
        if len(lists) != 1 or tuple(x.strip() for x in lists[0].split(",")) != expected:
            raise RuntimeError(f"Unexpected axiom report for {theorem}:\n{report}")

    for name, before, after, theorem in (
        (
            "ForgetOriginalGoal",
            "(eq : Conv s T (ordinaryBottom l))",
            "(eq : Conv s T T)",
            "convertible_grants_have_no_assignment",
        ),
        (
            "InhabitedProduct",
            "(.typing t (.pi (.univ k l) (.var 0)))",
            "(.typing t (.pi (.univ k l) (.univ k l)))",
            "no_universal_element",
        ),
        (
            "PermitUnlistedOrdinal",
            ".all grants.contains = true",
            ".all (fun _ => true) = true",
            "completed_convertible_needs_grant",
        ),
    ):
        lines = source.splitlines(keepends=True)
        start = next(
            i
            for i, line in enumerate(lines, 1)
            if line.startswith("theorem " + theorem + " ")
        )
        end = next(
            (
                i
                for i, line in enumerate(lines, 1)
                if i > start and line.strip() and not line[0].isspace()
            ),
            len(lines) + 1,
        )
        declaration = "".join(lines[start - 1 : end - 1])
        if declaration.count(before) != 1:
            raise ValueError(f"Expected a unique {name} mutation in {theorem}")
        lines[start - 1 : end - 1] = [declaration.replace(before, after)]
        status, report = run(name, "".join(lines))
        if not status or not any(f".lean:{i}:" in report for i in range(start, end)):
            raise RuntimeError(f"Expected {name} to fail in {theorem}:\n{report}")

    from soundness.strengthening.stored_graph_check import check_graph

    check_graph(run)
    from soundness.ordinary_wire.check_lean import check_theorems

    check_theorems(run)
    return run


def check(lean, compiler, out, module_dirs):
    from soundness.ordinary_wire.check_lean import check_examples
    from soundness.receiver.example import run_example

    run = check_proof(lean, out, module_dirs)
    check_examples(run, compiler, out)
    report = run_example(compiler, out, "universal_grants")
    (out / "universal_grants.log").write_text(report, encoding="utf8")
    if (
        "Universal grants: both literal levels matched all receiver decisions."
        not in report.splitlines()
    ):
        raise RuntimeError(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", nargs="+", type=Path, required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.modules)
