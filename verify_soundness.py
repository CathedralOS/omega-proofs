"""Rebuild and check the mechanized kernel results for the repository's Omega pin."""
from pathlib import Path
import os
import sys
import tempfile

import verify
from soundness.admission.check import checked_admission
from soundness.batch.check import check as check_batch
from soundness.binders.check_level import check as check_level_scope, check_summaries
from soundness.certificate.check import check as check_certificate
from soundness.context.check import check as check_context_lookup
from soundness.level_substitution.check import check as check_level_substitution
from soundness.closure.check import checked_closure
from soundness.levels.check_rust import check as check_universe_rust
from soundness.levels.check_loop import check as check_universe_loop
from soundness.levels.check_order import check as check_universe_order
from soundness.levels.check_equality import check as check_universe_equality
from soundness.reduction.check import check as check_reduction
from soundness.reduction.check_focus import check as check_focus
from soundness.reduction.check_rebuild import check as check_rebuild
from soundness.receiver.check import check as check_receiver
from soundness.signature.check import check as check_signature
from soundness.structural.check import check as check_structural
from soundness.typing.check import check as check_leaf_typing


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

    report = verify.run([lean, "-DwarningAsError=true", ROOT / "soundness/binders/Scope.lean"])
    (out / "scope.log").write_text(report, encoding="utf-8")
    check_theorems(report, {
        "Omega.Scope.required_exact": ("propext", "Classical.choice", "Quot.sound"),
        "Omega.Scope.cached_skip_sound": ("propext", "Classical.choice", "Quot.sound"),
        "Omega.Scope.accumulate_exact": ("propext",),
    })
    binder_cases = verify.run(["mbx", "run", "--locked", "--manifest-path", ROOT / "receiver/Cargo.toml",
                               "--example", "binder_fields"], cwd=verify.COMPILER)
    (out / "binder-fields.log").write_text(binder_cases, encoding="utf-8")

    levels = ROOT / "soundness/levels"
    matrix = out / "levels.tsv"
    report = verify.run([lean, "-DwarningAsError=true", "--run", levels / "UniverseLevels.lean", matrix])
    (out / "universe-lean.log").write_text(report, encoding="utf-8")
    check_theorems(report, {
        "OmegaProofs.Universe.traversal_terminates": (),
        **{"OmegaProofs.Universe." + name: ("propext", "Quot.sound")
           for name in ("normalize_preserves", "loop_result_sound", "levelsEqual_sound", "levelLeq_sound")},
    })
    comparison = verify.run(["mbx", "run", "--locked", "--manifest-path", levels / "Cargo.toml",
                             "--", matrix], cwd=verify.COMPILER)
    (out / "universe-kernel.log").write_text(comparison, encoding="utf-8")
    verus = os.environ.get("VERUS", "verus")
    check_universe_rust(verus, out / "universe-rust")
    check_universe_loop(verus, out / "universe-loop-rust")
    check_universe_equality(verus, out / "universe-equality-rust")
    check_universe_order(verus, verify.COMPILER, out / "universe-order-rust")
    check_level_scope(verus, verify.COMPILER, out / "level-scope-rust")
    check_summaries(verus, verify.COMPILER, out / "scope-summary-rust")
    check_focus(verus, verify.COMPILER, out / "focus-rust")
    check_rebuild(verus, verify.COMPILER, out / "rebuild-rust")
    check_structural(verus, verify.COMPILER, out / "structural-rust")
    check_context_lookup(verus, verify.COMPILER, out / "context-lookup-rust")
    check_leaf_typing(verus, verify.COMPILER, out / "leaf-typing-rust")
    check_level_substitution(verus, verify.COMPILER, out / "level-substitution-rust")
    check_certificate(verus, verify.COMPILER, out / "certificate-rust")
    check_signature(verus, out / "signature")
    check_batch(verus, out / "batch")
    print("Universe-level equality passed its Lean proofs and compiled Rust comparison.", flush=True)
    checked_admission(lean, omega, out / "admission")
    check_receiver(verus, verify.COMPILER, out / "receiver")
    checked_closure(lean, out / "closure")


if __name__ == "__main__":
    try:
        checks()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
