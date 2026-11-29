"""Compare the finite-graph proof with the production assumption-closure traversal."""
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import verify
from soundness.closure.check_rust import check as check_rust, default_verus, read_sources
from soundness.closure.check_loops import check as check_loops
from soundness.receiver.example import run_locked_binary


def checked_closure(lean, out, compiler=None):
    compiler = compiler or verify.COMPILER
    out.mkdir(parents=True, exist_ok=True)
    model = verify.run([lean, "--run", HERE / "Closure.lean"])
    (out / "lean.log").write_text(model, encoding="utf-8")
    for name in ["reach_iff_visited", "completed_authorization"]:
        if f"'Omega.Closure.{name}' does not depend on any axioms" not in model.splitlines():
            raise RuntimeError(f"Unexpected graph theorem axiom report for {name}")
    for name in ["assumption_iff", "authorization"]:
        report = f"'Omega.Closure.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if report not in model.splitlines():
            raise RuntimeError(f"Unexpected finite closure axiom report for {name}")
    rust = run_locked_binary(compiler, out, HERE, HERE / "src/main.rs", "omega-closure-check")
    (out / "rust.log").write_text(rust, encoding="utf-8")
    cases = lambda text: [line for line in text.splitlines() if line.startswith(("true ", "false "))]
    expected, observed = cases(model), cases(rust)
    if len(expected) != 1024 or len({row.rsplit(" ", 1)[0] for row in expected}) != 1024:
        raise RuntimeError("Expected all 1,024 distinct signature and root selections")
    if expected != observed:
        raise RuntimeError("Lean and Rust reported different closures. See lean.log and rust.log.")
    check_rust(default_verus(), out / "verus", compiler)
    check_loops(default_verus(), out / "verus", read_sources(compiler))
    print(f"Closure passed four Lean theorems, 1,024 Rust comparisons, and the Verus "
          f"traversal and executable loop proofs with eight source mutation controls. Evidence: {out}", flush=True)


if __name__ == "__main__":
    lean, _ = verify.lean_toolchain()
    verify.prepare_compiler()
    base = ROOT / ".out"
    base.mkdir(exist_ok=True)
    checked_closure(lean, Path(tempfile.mkdtemp(prefix="closure-", dir=base)))
