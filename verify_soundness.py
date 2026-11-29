"""Rebuild and check the mechanized kernel results for the repository's Omega pin."""
from pathlib import Path
import sys
import tempfile

import verify
from soundness.admission.check import checked_admission
from soundness.reduction.check import check as check_reduction


ROOT = verify.ROOT


def check_theorems(report, expectations):
    for theorem, dependencies in expectations.items():
        summary = (f"depends on axioms: [{', '.join(dependencies)}]" if dependencies
                   else "does not depend on any axioms")
        if f"'{theorem}' {summary}" not in report.splitlines():
            raise RuntimeError(f"Unexpected axiom report for {theorem}:\n{report}")


def checks():
    lean, version = verify.lean_toolchain()
    omega = verify.prepare_compiler()
    base = ROOT / ".out"
    base.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="soundness-", dir=base))
    revision = verify.run(["git", "rev-parse", "HEAD"], cwd=verify.COMPILER).strip()
    (out / "pins.txt").write_text(f"{version}\nOmega {revision}\n", encoding="utf-8")
    print(f"Soundness evidence: {out}", flush=True)
    check_reduction(lean, verify.COMPILER, out / "reduction")
    beta = ROOT / "soundness" / "reduction" / "Beta.lean"
    report = verify.run([lean, "-DwarningAsError=true", beta])
    (out / "beta.log").write_text(report, encoding="utf-8")
    check_theorems(report, {
        "Omega.Simple.beta_preserves": ("propext",),
        "Omega.Simple.scoped_beta_preserves": ("propext", "Classical.choice", "Quot.sound"),
    })
    capture = verify.run(["mbx", "run", "--locked", "--manifest-path", ROOT / "receiver/Cargo.toml",
                          "--example", "beta_capture"], cwd=verify.COMPILER)
    (out / "beta-capture.log").write_text(capture, encoding="utf-8")
    print("Reduction dispatch, simple beta preservation and the kernel capture control passed.", flush=True)

    levels = ROOT / "soundness/levels"
    matrix = out / "levels.tsv"
    report = verify.run([lean, "-DwarningAsError=true", "--run", levels / "UniverseLevels.lean", matrix])
    (out / "universe-lean.log").write_text(report, encoding="utf-8")
    check_theorems(report, {
        "OmegaProofs.Universe.traversal_terminates": (),
        **{"OmegaProofs.Universe." + name: ("propext", "Quot.sound")
           for name in ("normalize_preserves", "loop_result_sound", "levelsEqual_sound")},
    })
    comparison = verify.run(["mbx", "run", "--locked", "--manifest-path", levels / "Cargo.toml",
                             "--", matrix], cwd=verify.COMPILER)
    (out / "universe-kernel.log").write_text(comparison, encoding="utf-8")
    print("Universe-level equality passed its Lean proofs and compiled Rust comparison.", flush=True)
    checked_admission(lean, omega, out / "admission")


if __name__ == "__main__":
    try:
        checks()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
