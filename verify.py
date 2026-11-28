"""Verify the Lean declaration and its Omega port from the two pinned revisions."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
COMPILER = ROOT / ".omega"
SOURCE = ROOT / "proofs" / "Bool.and_comm" / "law.omg"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def run(args, *, cwd=ROOT, env=None, expected=(0,)):
    result = subprocess.run(
        args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        encoding="utf-8", errors="replace",
    )
    if result.returncode not in expected:
        raise RuntimeError(
            f"{subprocess.list2cmdline([str(x) for x in args])} exited "
            f"{result.returncode} (expected {expected})\n{result.stdout}"
        )
    return result.stdout


def verify_lean():
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        raise RuntimeError("Install elan or set LEAN to the pinned lean executable.")
    version = run([lean, "--version"])
    if LEAN_COMMIT not in version:
        raise RuntimeError(f"Expected Lean commit {LEAN_COMMIT}. Got {version.strip()}")
    report = run([lean, "lean/BoolAndComm.lean"])
    if "'OmegaProofs.boolAndComm' does not depend on any axioms" not in report.splitlines():
        raise RuntimeError(f"Unexpected Lean axiom report:\n{report}")
    return f"{version.strip()}\n{report.strip()}\n"


def prepare_compiler():
    revision = (ROOT / "omega-revision").read_text().strip()
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise RuntimeError("omega-revision must contain a full commit hash.")
    if not COMPILER.exists():
        run(["git", "init", COMPILER])
        run(["git", "remote", "add", "origin", "https://github.com/CathedralOS/Omega.git"], cwd=COMPILER)
    current = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=COMPILER,
                             capture_output=True, text=True)
    if current.stdout.strip() != revision:
        if run(["git", "status", "--porcelain"], cwd=COMPILER).strip():
            raise RuntimeError("The local .omega checkout has changes. Preserve them before updating the pin.")
        run(["git", "fetch", "--depth=1", "origin", revision], cwd=COMPILER)
        run(["git", "checkout", "--detach", revision], cwd=COMPILER)
    if run(["git", "status", "--porcelain"], cwd=COMPILER).strip():
        raise RuntimeError("The pinned Omega checkout must be clean for a reproducible build.")
    print(f"Building Omega {revision}", flush=True)
    build = run(["mbx", "build", "-p", "omega", "--message-format=json"], cwd=COMPILER)
    for line in build.splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if item.get("reason") == "compiler-artifact" and item["target"]["name"] == "omega" and item.get("executable"):
                return Path(item["executable"])
    raise RuntimeError(f"The build did not report an omega executable.\n{build[-3000:]}")


def verify():
    lean_report = verify_lean()
    print(lean_report, end="", flush=True)
    omega = prepare_compiler()
    output_base = ROOT / ".out"
    output_base.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="Bool.and_comm-", dir=output_base))
    (out / "lean.log").write_text(lean_report, encoding="utf-8")
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(COMPILER / "source" / "library"))

    def compiler(*args, expected=(0,)):
        return run(["mbx", "exec", str(omega), *args], cwd=SOURCE.parent, env=env, expected=expected)

    report = compiler("--check", SOURCE.name)
    (out / "omega-check.log").write_text(report, encoding="utf-8")
    artifact = out / "and_comm.psi"
    compiler("--emit-psi", str(artifact), "main.omg")
    print(f"Omega accepted the theorem and wrote {artifact}", flush=True)

    text = SOURCE.read_text(encoding="utf-8")
    rhs = "(y && x)"
    if text.count(rhs) != 1:
        raise RuntimeError("Expected one right-hand conjunction in the theorem.")
    negative = out / "negative"
    negative.mkdir()
    twin = negative / SOURCE.name
    twin.write_text(text.replace(rhs, "(y || x)"), encoding="utf-8")
    refusal = compiler("--check", str(twin), expected=(1, 2))
    (out / "omega-refusal.log").write_text(refusal, encoding="utf-8")
    if not ("cannot prove ensures contract for exit from and_comm" in refusal
            and "x && y == y || x" in refusal):
        raise RuntimeError(f"Expected an unproved contract for AND vs OR.\n{refusal}")
    print("Omega left the AND-versus-OR guarantee unproved.", flush=True)

    replay = run(["mbx", "run", "--locked", "--manifest-path", ROOT / "receiver" / "Cargo.toml",
                  "--", artifact], cwd=COMPILER, env=env)
    (out / "omega-replay.log").write_text(replay, encoding="utf-8")
    print(replay.strip())


if __name__ == "__main__":
    try:
        verify()
    except (OSError, RuntimeError) as error:
        sys.exit(str(error))
