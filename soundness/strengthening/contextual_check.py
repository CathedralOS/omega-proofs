"""Verify ordinary grants in the shared dependent typing calculus."""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

from soundness.closure.library import core_source

HERE = Path(__file__).resolve().parent
MODULES = (
    "ClosureCore",
    "Strengthening",
    "ArenaGrants",
    "NestedArena",
    "GlobalTerms",
    "GlobalTyping",
    "AuthorizedTelescope",
    "ContextualGrants",
    "GrantExamples",
)


def check(lean, out, module_dirs):
    pin = (HERE.parents[1] / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {pin}," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"expected Lean {pin}")
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (out, *module_dirs)),
    )

    def run(name, *, compile=False):
        args = [lean, "-DwarningAsError=true"]
        if compile:
            args.extend(["-o", name + ".olean"])
        result = subprocess.run(
            [*args, name + ".lean"],
            check=False,
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf8",
            errors="replace",
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf8")
        return result.returncode, report

    for name in MODULES:
        src = out / (name + ".lean")
        if name == "ClosureCore":
            src.write_text(core_source(), encoding="utf8")
        else:
            shutil.copyfile(HERE / src.name, src)
        code, report = run(name, compile=True)
        if code or "sorryAx" in report:
            raise RuntimeError(report)
        if name in ("ContextualGrants", "GrantExamples"):
            for line in src.read_text(encoding="utf8").splitlines():
                if line.startswith("#print axioms "):
                    theorem = line.split()[-1]
                    deps = "[propext, Quot.sound]"
                    if theorem in (
                        "report_authorizes",
                        "authorized_judgment",
                        "completed_grants",
                        "nested_contextual",
                        "no_premises",
                        "authorized_eta",
                        "goal_only_grant",
                        "missing_goal_grant",
                    ):
                        deps = "[propext, Classical.choice, Quot.sound]"
                    elif theorem == "unchecked_goal_converts":
                        deps = "[propext]"
                    expected = f"'Omega.Strengthening.GlobalTerms.{theorem}' depends on axioms: {deps}"
                    if expected not in report.splitlines():
                        raise RuntimeError(
                            f"Unexpected axiom report for {theorem}:\n{report}"
                        )

    controls = (
        (
            "ForgetUnfolding",
            "GlobalTerms",
            "d.body = some b → g i = closed g b",
            "d.body = some b → True",
            "Unfolds.wk",
        ),
        (
            "InlineTypeForBody",
            "AuthorizedTelescope",
            "let x := closed w.values b",
            "let x := closed w.values d.ty",
            "finite_prefix",
        ),
        (
            "CheckWitnessForGoal",
            "ContextualGrants",
            "(goal : Checks s Γ T (.univ level))\n    (permit",
            "(goal : Checks s Γ t (.univ level))\n    (permit",
            "authorized_judgment",
        ),
        (
            "WalkWitnessTwice",
            "ContextualGrants",
            "(walk : Closure.Run (next get rows) [] (heapRoots handles w e) out)",
            "(walk : Closure.Run (next get rows) [] (heapRoots handles w w) out)",
            "completed_grants",
        ),
        (
            "IgnoreGrantList",
            "ContextualGrants",
            "(policy : found.all (fun i => grants.contains i) = true)",
            "(policy : found.all (fun _ => true) = true)",
            "report_authorizes",
        ),
    )
    for name, module, before, after, theorem in controls:
        text = (out / (module + ".lean")).read_text(encoding="utf8")
        if text.count(before) != 1:
            raise ValueError(f"Expected a unique {name} mutation")
        mutated = text.replace(before, after)
        (out / (name + ".lean")).write_text(mutated, encoding="utf8")
        code, report = run(name)
        lines = mutated.splitlines()
        start = next(
            i
            for i, l in enumerate(lines, 1)
            if l.startswith("theorem " + theorem + " ")
        )
        end = next(
            (
                i
                for i, l in enumerate(lines, 1)
                if i > start and l and not l[0].isspace()
            ),
            len(lines) + 1,
        )
        if not code or not any(f".lean:{i}:" in report for i in range(start, end)):
            raise RuntimeError(f"Expected {name} to invalidate {theorem}:\n{report}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", nargs="+", type=Path, required=True)
    args = parser.parse_args()
    check(args.lean, args.out, args.modules)
