"""Check the admission model against Omega's receiver at this project's pins."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import verify  # Share the corpus runner's exact Lean and Omega pin checks.


def checked_admission(lean, omega, out):
    """Run after preparing the pinned tools; out is a writable evidence directory."""
    out.mkdir(parents=True, exist_ok=True)
    model = verify.run([lean, "--run", HERE / "Admission.lean"])
    (out / "lean.log").write_text(model, encoding="utf-8")
    names = ["accepted", "caller_sound", "compose", "batch_sound"]
    for name in names:
        if f"'Omega.Admission.{name}' does not depend on any axioms" not in model.splitlines():
            raise RuntimeError(f"Unexpected Lean axiom report for {name}")
    expected = [row for row in model.splitlines() if row.startswith(("true ", "false "))]
    if len(expected) != 64 or len({row.rsplit(" ", 1)[0] for row in expected}) != 64:
        raise RuntimeError("The model must generate 64 distinct policy inputs")
    if sum(row.endswith(" true") for row in expected) != 1:
        raise RuntimeError("Exactly one policy case should authorize this proof")

    receiver = ["mbx", "run", "--quiet", "--locked", "--manifest-path", HERE / "Cargo.toml",
                "--target-dir", ROOT / "receiver" / "target", "--"]
    result = verify.run(receiver)
    (out / "rust.log").write_text(result, encoding="utf-8")
    observed = [row for row in result.splitlines() if row.startswith(("true ", "false "))]
    if expected != observed:
        raise RuntimeError("Lean and the production single-actual receiver disagree. See lean.log and rust.log.")
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source" / "library"))
    for kind, port in [("bool", "Eq.symm.Bool"), ("integer", "UInt64.le_trans")]:
        trusted = out / (kind + "-reference.psi")
        received = out / (kind + "-received.psi")
        for artifact in (trusted, received):
            verify.run(["mbx", "exec", omega, "--emit-psi", artifact, "main.omg"],
                       env=env, cwd=ROOT / "proofs" / port)
        report = verify.run(receiver + [kind, received, trusted])
        (out / (kind + "-batch.log")).write_text(report, encoding="utf-8")
    print(f"Admission passed four Lean theorems, 64 single-actual policy cases, "
          f"and two source-bound module checks. Evidence: {out}", flush=True)


if __name__ == "__main__":
    lean, _ = verify.lean_toolchain()
    omega = verify.prepare_compiler()
    base = ROOT / ".out"
    base.mkdir(exist_ok=True)
    checked_admission(lean, omega, Path(tempfile.mkdtemp(prefix="admission-", dir=base)))
