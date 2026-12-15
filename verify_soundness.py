"""Rebuild and check the mechanized kernel results for the repository's Omega pin."""
from pathlib import Path
import os
import sys
import tempfile

import verify
from soundness.admission.check import checked_admission
from soundness.application.check import check as check_application
from soundness.arena.allocation import check as check_arena_allocation
from soundness.arena.allocation_journal import check as check_allocation_journal
from soundness.arena.check import (
    check as check_arena_lookup, check_bound as check_arena_bound,
    check_insert as check_arena_insert, check_store as check_arena_store,
)
from soundness.arena.check_arity import check as check_parameter_arity
from soundness.batch.check import check as check_batch
from soundness.batch_import.check import check as check_batch_import
from soundness.application_typed.check import check as check_application_typed
from soundness.compiler_source.check import check as check_compiler_source
from soundness.level_bounds.check import check as check_level_bounds
from soundness.telescope.check import check as check_telescope
from soundness.binders.check_level import check as check_level_scope, check_summaries
from soundness.certificate.check import check as check_certificate
from soundness.context.check import check as check_context_lookup
from soundness.conversion.check import check as check_conversion
from soundness.conversion_heads.check import check as check_conversion_heads
from soundness.binder_conversion.check import check as check_binder_conversion
from soundness.binder_semantics.check import check as check_binder_semantics
from soundness.binder_cases.check import check as check_binder_cases
from soundness.binder_entry.check import check as check_binder_entry
from soundness.arena_tree.check import check as check_arena_tree
from soundness.arena_tree.runtime_check import check as check_runtime_readback
from soundness.id_conversion.check import check as check_id_conversion
from soundness.dependent.check import check as check_dependent
from soundness.driver_flow.check import check as check_driver_flow
from soundness.parametric_constant.check import check as check_parametric_constant
from soundness.inference_cache.session_check import check_session_cache
from soundness.index_family.check import check as check_index_family
from soundness.index_receiver.check import check as check_index_receiver
from soundness.index_typing.check import check as check_index_typing
from soundness.indexed_roots.check import check as check_indexed_roots
from soundness.module_roster.check import check as check_module_roster
from soundness.identity.check import check as check_identity
from soundness.formation_comparison.check import check as check_formation_comparison
from soundness.formation_typing.strict_check import check as check_strict
from soundness.formation_lambda.check import check as check_formation_lambda
from soundness.formation_levels.check import check as check_formation_levels
from soundness.formation_receiver.check import check as check_formation_receiver
from soundness.formation_rust.check import check as check_formation_rust
from soundness.formation_typing.check import check as check_formation_typing
from soundness.function_eta_rust.check import check as check_function_eta_rust
from soundness.application_conversion_rust.check import check as check_application_conversion_rust
from soundness.recursive_conversion.check import check as check_recursive_conversion
from soundness.ground.check import check as check_ground
from soundness.typed_beta.check import check as check_typed_beta
from soundness.inference_cache.check import check as check_inference_cache
from soundness.importing.check import check as check_import
from soundness.level_substitution.check import check as check_level_substitution
from soundness.key.check import check as check_carrier_rows
from soundness.key_levels.check import check as check_level_rows
from soundness.key_binding.check import check as check_key_binding
from soundness.key_table.check import check as check_key_table
from soundness.key_framing.check import check as check_key_framing
from soundness.strengthening.check import check as check_strengthening
from soundness.inductive.check import check as check_inductive
from soundness.iota.check import check as check_iota
from soundness.iota_cases.check import check as check_iota_cases
from soundness.iota_dispatch.check import check as check_iota_dispatch
from soundness.iota_family_type.check import check as check_iota_family_type
from soundness.iota_formation.check import check as check_iota_formation
from soundness.iota_formation_cases.check import check as check_iota_formation_cases
from soundness.iota_hypothesis.check import check as check_iota_hypothesis
from soundness.iota_parsing.check import check as check_iota_parsing
from soundness.iota_registration.check import check as check_iota_registration
from soundness.closure.check import checked_closure
from soundness.levels.check_rust import check as check_universe_rust
from soundness.levels.check_loop import check as check_universe_loop
from soundness.levels.check_order import check as check_universe_order
from soundness.levels.check_equality import check as check_universe_equality
from soundness.reduction.check import check as check_reduction
from soundness.reduction.check_focus import check as check_focus
from soundness.reduction.check_rebuild import check as check_rebuild
from soundness.receiver.check import check as check_receiver
from soundness.remapping.check import check as check_remapping
from soundness.remap_leaves.check import check as check_remap_leaves
from soundness.term_shift.check import check as check_term_shift
from soundness.term_levels.check import check as check_term_levels
from soundness.term_substitution.check import check as check_term_substitution
from soundness.signature.check import check as check_signature
from soundness.structural.check import check as check_structural
from soundness.synchronization import psi, psi_compiler, psi_coop, psi_native, psi_nested, psi_parallel, psi_portable, psi_production
from soundness.synchronization.check import check as check_synchronization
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
    if sys.argv[1:2] == ["--psi-source-measure"]:
        return psi_compiler.check(lean, check_theorems, sys.argv[2:], sources_only=True)
    if sys.argv[1:2] == ["--psi-workload"]:
        return psi_compiler.check_workload(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] == ["--psi-mandatory"]:
        return psi_compiler.check_mandatory(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] == ["--psi-host-review"]:
        return psi_compiler.check_host_review(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] == ["--psi-installations"]:
        return psi_compiler.check_installations(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] == ["--psi-corpus"]:
        return psi_compiler.check_corpus(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] == ["--psi-dispatch"]:
        return psi_compiler.check_dispatch(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] == ["--psi-reports"]:
        return psi_compiler.check_reports(lean, check_theorems, sys.argv[2:])
    if sys.argv[1:2] in (["--psi-compiler"], ["--psi-build-compiler"]):
        return psi_compiler.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-compiler")
    if sys.argv[1:2] in (["--psi-parallel"], ["--psi-build-parallel"]):
        return psi_parallel.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-parallel")
    if sys.argv[1:2] in (["--psi-coop"], ["--psi-build-coop"]):
        return psi_coop.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-coop")
    if sys.argv[1:2] in (["--psi-native"], ["--psi-build-native"]):
        return psi_native.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-native")
    if sys.argv[1:2] in (["--psi-production"], ["--psi-build-production"]):
        return psi_production.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-production")
    if sys.argv[1:2] in (["--psi-portable"], ["--psi-build-portable"]):
        return psi_portable.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-portable")
    if sys.argv[1:2] in (["--psi-nested"], ["--psi-build-nested"]):
        return psi_nested.check(lean, check_theorems, sys.argv[2:], build=sys.argv[1] == "--psi-build-nested")
    if sys.argv[1:2] in (["--psi-sync"], ["--psi-saved"], ["--psi-publish"], ["--psi-build"]):
        return psi.check(lean, check_theorems, sys.argv[2:], mode=sys.argv[1].removeprefix("--psi-"))
    if sys.argv[1:2] == ["--synchronization"]:
        if len(sys.argv) > 3:
            raise ValueError("Usage: verify_soundness.py --synchronization [Omega-checkout]")
        compiler = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
        with tempfile.TemporaryDirectory(prefix="omega-synchronization-") as directory:
            check_synchronization(lean, Path(directory), check_theorems, compiler)
        return
    omega = verify.prepare_compiler()
    base = ROOT / ".out"
    base.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="soundness-", dir=base))
    revision = verify.run(["git", "rev-parse", "HEAD"], cwd=verify.COMPILER).strip()
    (out / "pins.txt").write_text(f"{version}\nOmega {revision}\n", encoding="utf-8")
    print(f"Soundness evidence: {out}", flush=True)
    check_synchronization(lean, out / "synchronization", check_theorems)
    check_reduction(lean, verify.COMPILER, out / "reduction")
    check_dependent(lean, out / "dependent")
    check_parametric_constant(lean, verify.COMPILER, out / "parametric-constant")
    check_driver_flow(lean, verify.COMPILER, out / "driver-flow")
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
    check_arena_lookup(verus, verify.COMPILER, out / "arena")
    check_arena_insert(verus, verify.COMPILER, out / "arena")
    check_arena_store(verus, verify.COMPILER, out / "arena")
    check_arena_allocation(verus, verify.COMPILER, out / "arena")
    check_allocation_journal(verus, verify.COMPILER, out / "arena")
    check_arena_tree(verus, verify.COMPILER, out / "arena-tree")
    check_arena_bound(verus, verify.COMPILER, out / "arena")
    check_parameter_arity(verus, verify.COMPILER, out / "arena")
    check_rebuild(verus, verify.COMPILER, out / "rebuild-rust")
    check_remapping(verus, verify.COMPILER, out / "remapping")
    check_remap_leaves(lean, verus, verify.COMPILER, out / "remap-leaves")
    check_term_shift(verus, verify.COMPILER, out / "term-shift")
    check_term_substitution(lean, verus, verify.COMPILER, out / "term-substitution")
    check_telescope(lean, verus, verify.COMPILER, out / "telescope", out / "term-substitution")
    check_structural(verus, verify.COMPILER, out / "structural-rust")
    check_conversion(verus, verify.COMPILER, out / "conversion")
    check_conversion_heads(verus, verify.COMPILER, out / "conversion-heads")
    check_binder_semantics(lean, out / "binder-semantics")
    check_binder_conversion(lean, verify.COMPILER, out / "binder-conversion")
    check_binder_entry(verus, verify.COMPILER, out / "binder-entry")
    check_id_conversion(lean, verify.COMPILER, out / "id-conversion")
    check_binder_cases(verify.COMPILER, out / "binder-cases")
    check_identity(lean, verify.COMPILER, out / "identity")
    check_ground(verus, verify.COMPILER, out / "ground")
    check_application(verus, verify.COMPILER, out / "application")
    check_application_typed(lean, verus, verify.COMPILER, out / "application-typed")
    check_typed_beta(lean, verus, verify.COMPILER, out / "typed-beta")
    check_indexed_roots(verus, verify.COMPILER, out / "indexed-roots")
    check_module_roster(verus, verify.COMPILER, out / "module-roster", omega)
    check_inference_cache(verus, verify.COMPILER, out / "inference-cache", lean)
    check_context_lookup(verus, verify.COMPILER, out / "context-lookup-rust")
    check_leaf_typing(verus, verify.COMPILER, out / "leaf-typing-rust")
    check_level_substitution(verus, verify.COMPILER, out / "level-substitution-rust")
    check_term_levels(verus, verify.COMPILER, out / "term-levels")
    check_certificate(verus, verify.COMPILER, out / "certificate-rust")
    check_signature(verus, out / "signature")
    check_batch(verus, out / "batch")
    check_batch_import(verus, verify.COMPILER, out / "batch-import")
    print("Universe-level equality passed its Lean proofs and compiled Rust comparison.", flush=True)
    checked_admission(lean, omega, out / "admission")
    check_receiver(verus, verify.COMPILER, out / "receiver")
    check_carrier_rows(verus, verify.COMPILER, out / "carrier-rows")
    check_level_rows(verus, verify.COMPILER, out / "carrier-level-rows")
    check_key_table(lean, verus, verify.COMPILER, out / "carrier-key-table")
    check_key_framing(lean, verify.COMPILER, out / "carrier-framing", out / "carrier-key-table")
    check_key_binding(lean, verus, verify.COMPILER, out / "carrier-key-binding", out / "carrier-key-table")
    check_strengthening(lean, out / "strengthening")
    check_inductive(verus, verify.COMPILER, out / "inductive")
    check_iota_parsing(verus, verify.COMPILER, out / "iota-parsing")
    check_iota_registration(verus, verify.COMPILER, out / "iota-registration")
    check_iota_dispatch(verus, verify.COMPILER, out / "iota-dispatch")
    check_iota_hypothesis(lean, verify.COMPILER, out / "iota-hypothesis")
    check_iota(lean, verus, verify.COMPILER, out / "iota", out / "iota-hypothesis")
    check_iota_cases(verify.COMPILER, out / "iota-cases")
    check_iota_family_type(lean, verify.COMPILER, out / "iota-family-type")
    check_iota_formation(lean, verify.COMPILER, out / "iota-formation", out / "term-substitution",
                         out / "telescope", out / "iota", out / "iota-hypothesis", out / "iota-family-type")
    check_index_family(verus, verify.COMPILER, out / "index-family")
    check_index_typing(lean, verify.COMPILER, out / "index-typing", out / "term-substitution",
                       out / "telescope", out / "iota-formation", out / "iota",
                       out / "iota-hypothesis", out / "iota-family-type")
    check_index_receiver(verify.COMPILER, out / "index-receiver")
    check_formation_levels(lean, verify.COMPILER, out / "formation-levels", out / "term-substitution")
    check_formation_rust(verus, verify.COMPILER, out / "formation-rust")
    check_function_eta_rust(verus, verify.COMPILER, out / "function-eta-rust")
    check_application_conversion_rust(verus, verify.COMPILER, out / "application-conversion-rust")
    formation_modules = check_formation_typing(lean, verify.COMPILER, out / "formation-typing", out / "term-substitution",
                           out / "index-typing", out / "formation-levels", out / "binder-conversion")
    check_recursive_conversion(lean, verify.COMPILER, out / "recursive-conversion", out / "term-substitution",
                               out / "index-typing", out / "formation-levels", out / "formation-typing")
    check_strict(lean, verify.COMPILER, out / "compiled-strict", [out / "driver-flow", *formation_modules])
    check_session_cache(lean, out / "session-cache", [out / "driver-flow", *formation_modules])
    check_runtime_readback(lean, verify.COMPILER, out / "runtime-readback",
                           [out / "session-cache", out / "driver-flow", *formation_modules])
    check_formation_lambda(lean, verify.COMPILER, out / "formation-lambda", out / "term-substitution",
                           out / "index-typing", out / "formation-typing")
    check_formation_receiver(verify.COMPILER, out / "formation-receiver")
    check_formation_comparison(lean, verify.COMPILER, out / "formation-comparison", out / "term-substitution",
                               out / "index-typing", out / "formation-levels", out / "formation-typing")
    check_iota_formation_cases(verify.COMPILER, out / "iota-formation-cases")
    check_level_bounds(verus, verify.COMPILER, out / "universe-bounds")
    check_compiler_source(verify.COMPILER, out / "compiler-source")
    check_import(verus, verify.COMPILER, out / "certificate-import")
    checked_closure(lean, out / "closure")


if __name__ == "__main__":
    try:
        checks()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
