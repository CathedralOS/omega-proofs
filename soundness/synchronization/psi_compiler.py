"""Build the checked source compiler and measure its actual acceptance."""
from collections import Counter
import csv
import hashlib
import json
import os
from pathlib import Path
import re

import verify
from . import psi, psi_cli_host, psi_extension, psi_native, psi_nested, psi_production

SOURCE = psi.SOURCE
HOSTED_MAIN = Path("source/application/main.omg")
CONSTRUCTION_MAINS = (Path("bootstrap/omega/construction/main.omg"),
                      Path("source/application/construction/main.omg"))
PUBLICATION_CHECKS = "directory=checked identity=checked targets=checked control-bytes=checked"
MODULES = {
    "PsiCompilerSource": {"source_exact": psi.CLASSICAL},
    "PsiCompilerLower": {"source_safe": ("propext", "Quot.sound"),
                         "forward": psi.CLASSICAL, "backward": psi.CLASSICAL,
                         "runtime_refines": psi.CLASSICAL},
    "PsiCompilerGate": dict.fromkeys(
        ("elaborated", "compile_exact", "load_exact", "no_substitution"), psi.CLASSICAL),
    "PsiCompilerSafety": dict.fromkeys(
        ("compilation_admitted", "executable_iff", "run_iff", "execution_refines",
         "omega_deadlock_free", "run_safe"), psi.CLASSICAL),
}
MODULES = {module: {f"Compiler.{name}": axioms for name, axioms in checks.items()}
           for module, checks in MODULES.items()}
TARGETS = {
    "PsiCompatibility": {f"Compiler.Compatibility.{name}": psi.CLASSICAL for name in (
        "absence_iff", "unsupported", "append_iff", "no_witness",
    )},
    "PsiSerialDispatch": {
        **dict.fromkeys((f"Compiler.Serial.{n}" for n in ("exact_rows", "no_escape", "serial_safe",
                                                       "included", "exclusion", "graph_safe", "access_exact")),
                        ("propext", "Quot.sound")),
        "Compiler.Serial.access_refines": ("propext",),
        "Compiler.Serial.numeric_refines": ("propext",),
        "Compiler.Serial.installed_local": ("propext",),
        "Compiler.Serial.immediate": psi.CLASSICAL,
        "Compiler.Serial.handoff": ("propext",),
        "Compiler.Serial.duration_exact": psi.CLASSICAL,
        "Compiler.Serial.timer_refines": ("propext", "Quot.sound"),
        "Compiler.Serial.automatic": psi.CLASSICAL,
        "Compiler.Serial.neutral_safe": psi.CLASSICAL,
    },
    "PsiHostedAdmission": {
        **{f"Compiler.Hosted.{name}": psi.CLASSICAL for name in (
            "row_iff", "refines", "standalone_safe", "neutral_auto", "unknown_refused", "dormant",
        )},
        "Compiler.Hosted.identity": ("propext", "Quot.sound"),
        "Compiler.Hosted.mismatch": ("propext", "Quot.sound"),
    },
    "PsiHostedExecution": {
        "Compiler.Hosted.policy_reviewed": (),
        "Compiler.Hosted.catalog_successor": psi.CLASSICAL,
        "Compiler.Hosted.atomic_successor": ("propext", "Quot.sound"),
        "Compiler.Hosted.launch_iff": ("propext", "Quot.sound"),
        "Compiler.Hosted.execution_admitted": ("propext", "Quot.sound"),
        "Compiler.Hosted.stack_refines": psi.CLASSICAL,
        "Compiler.Hosted.hosted_deadlock_free": psi.CLASSICAL,
    },
    "PsiHostedLink": {f"Compiler.Hosted.Link.{name}": psi.CLASSICAL for name in (
        "exact_link", "edges", "site", "automatic", "safe",
        "selected", "unoffered", "neutral", "certified_safe",
    )},
    "PsiHostedGate": {
        **{f"Compiler.Hosted.Gate.{name}": psi.CLASSICAL for name in (
            "unreported_iff", "mandatory", "replay_safe", "no_report",
        )},
        "Compiler.Hosted.Gate.reported_iff": ("propext", "Quot.sound"),
        "Compiler.Hosted.Gate.replay_iff": ("propext", "Quot.sound"),
    },
    "PsiProviderIdentity": {f"Compiler.Hosted.Link.{name}": psi.CLASSICAL for name in (
        "unique_provider", "replay_unique", "launch_safe", "paired", "paired_execution", "neutral_reported",
    )},
    "PsiGuestLoans": {
        "Compiler.Hosted.Loans.preserves": ("propext",),
        "Compiler.Hosted.Loans.no_host": ("propext",),
        "Compiler.Hosted.Loans.transfer_iff": ("propext", "Quot.sound"),
        "Compiler.Hosted.Loans.successor": ("propext", "Quot.sound"),
    },
    "PsiNativeInput": {
        **{f"Compiler.NativeInput.{name}": ("propext", "Quot.sound") for name in (
            "passes", "refusal", "local_check", "local_safe",
        )},
        "Compiler.NativeInput.automatic": psi.CLASSICAL,
        "Compiler.NativeInput.hosted_passes": psi.CLASSICAL,
        "Compiler.NativeInput.isolated_local": psi.CLASSICAL,
        "Compiler.NativeInput.isolated_safe": psi.CLASSICAL,
    },
    "PsiHostedRows": {f"Compiler.Hosted.Gate.{name}": psi.CLASSICAL for name in (
        "reported_rows", "forced_refusal", "fence_fallback",
    )},
    "PsiAtomicPolicy": {
        "Compiler.AtomicPolicy.exact_policy": ("propext",),
        "Compiler.AtomicPolicy.producers_agree": ("propext",),
        "Compiler.AtomicPolicy.illegal_refused": psi.CLASSICAL,
    },
    "PsiMandatory": {
        **{f"Compiler.Mandatory.{name}": ("propext", "Quot.sound") for name in (
            "screen_iff", "refines", "no_escape", "no_reentry",
        )},
        **{f"Compiler.Mandatory.{name}": psi.CLASSICAL for name in (
            "publish_safe", "no_hardware",
            "neutral_iff", "no_blocked_group", "launch_iff", "deadlock_free",
        )},
    },
    "PsiCallbackReview": {
        "Compiler.CallbackReview.complete": ("propext", "Quot.sound"),
        "Compiler.CallbackReview.exact_application": ("propext", "Quot.sound"),
        "Compiler.CallbackReview.no_authority": psi.CLASSICAL,
        "Compiler.CallbackReview.all_paths": psi.CLASSICAL,
        "Compiler.CallbackReview.isolated": psi.CLASSICAL,
        "Compiler.CallbackReview.separation": psi.CLASSICAL,
    },
    "PsiSelfFetch": {
        "Compiler.SelfFetch.suffix_checked": (),
        "Compiler.SelfFetch.scan_sound": ("propext", "Quot.sound"),
        "Compiler.SelfFetch.exact_position": ("propext", "Quot.sound"),
        "Compiler.SelfFetch.unique_address": ("propext", "Quot.sound"),
        "Compiler.SelfFetch.exact_fetch": ("propext", "Quot.sound"),
        "Compiler.SelfFetch.invariant": ("propext", "Quot.sound"),
        **{f"Compiler.SelfFetch.{name}": psi.CLASSICAL for name in (
            "policy", "no_escape", "no_blocked_group",
        )},
    },
    "PsiSelfBytes": {
        "Compiler.SelfBytes.absent": ("propext", "Quot.sound"),
        "Compiler.SelfBytes.bound": psi.CLASSICAL,
        "Compiler.SelfBytes.frame": ("propext", "Quot.sound"),
    },
    "PsiSelfPublication": {f"Compiler.LocalPsi.{name}": psi.CLASSICAL for name in (
        "tally_zero", "scan_iff", "parsed", "interpreted", "publication_iff", "admission",
        "typed_neutral", "shared", "dormant", "no_blocked_group", "launch", "all_dispatches", "saved_frames",
    )},
    "PsiReopen": {f"Compiler.Reopen.{name}": psi.CLASSICAL for name in (
        "zero_iff", "interpreted", "pending", "ready_iff", "executable_iff", "no_blocked_group",
        "local_count", "selection", "every_step",
    )},
    "PsiRequestIndex": {
        "Compiler.RequestIndex.unique": psi.CLASSICAL,
        "Compiler.RequestIndex.indexed": ("propext", "Quot.sound"),
        "Compiler.RequestIndex.ordinary": psi.CLASSICAL,
        "Compiler.RequestIndex.exact": psi.CLASSICAL,
    },
    "PsiDirectTransfer": {
        "Compiler.Direct.closed_graph": ("propext",),
        **{f"Compiler.Direct.{name}": ("propext", "Quot.sound") for name in (
            "coverage", "bijection", "body_policy", "matched_call", "plan_used",
            "unmarked_call", "nonwaiting_atomic",
        )},
        **{f"Compiler.Direct.{name}": psi.CLASSICAL for name in (
            "synchronous", "immediate_or_call", "invariant", "no_wait", "serial_transfer",
        )},
    },
    "PsiPortableProvider": {f"Compiler.Pending.{name}": psi.CLASSICAL for name in (
        "choice_iff", "serialize_iff", "all_bodies", "choice_refused",
        "exception_iff", "checkedLaunch_iff", "pending_no_install",
    )},
    "PsiSavedOutput": {
        "Compiler.SavedOutput.missing_entry": ("propext",),
        "Compiler.SavedOutput.any_driver": ("propext",),
        **{f"Compiler.SavedOutput.{name}": psi.CLASSICAL for name in (
            "admitted", "every_block", "no_escape", "no_blocked_group", "wasm_closed",
        )},
    },
    "PsiScalarOutput": {
        "Compiler.ScalarOutput.branch_ok": ("propext",),
        **{f"Compiler.ScalarOutput.{name}": psi.CLASSICAL for name in (
            "scan_exact", "selected", "incomplete", "bad_frame", "hidden_shift", "unsupported", "no_blocked",
            "compact_ok", "ranked", "kept_entry", "retained", "dormant", "both_safe",
            "strict_body", "native_shift", "inspection", "inspected_safe", "claim_ok", "site_ok", "guarded_safe",
        )},
    },
    "PsiPortableBatch": {f"Compiler.PortableBatch.{name}": psi.CLASSICAL for name in (
        "batch_exact", "same_catalog",
    )},
    "PsiWasmBytes": {
        "Compiler.WasmBytes.exact_image": ("propext",),
        "Compiler.WasmBytes.step_refines": ("propext", "Quot.sound"),
        "Compiler.WasmBytes.all_steps": ("propext", "Quot.sound"),
        "Compiler.WasmBytes.source_bound": psi.CLASSICAL,
        "Compiler.WasmBytes.run_safe": psi.CLASSICAL,
    },
    "PsiCliOutput": {
        "Compiler.CliOutput.view_exact": ("propext",),
        "Compiler.CliOutput.return_room": ("propext", "Quot.sound"),
        **{f"Compiler.CliOutput.{name}": psi.CLASSICAL for name in (
            "complete", "trap_only", "non_scalar", "ordinary_body",
            "ordinary", "both_readers", "output_safe",
        )},
    },
    "PsiCertified": {f"Compiler.Mandatory.{name}": psi.CLASSICAL for name in (
        "run_refines", "run_safe",
    )},
    "PsiCursor": {
        **{f"Compiler.Cursor.{name}": psi.CLASSICAL for name in (
            "checked_fetch", "opaque_refused", "entry_ready", "dispatch_refines",
            "step_refines", "run_refines", "unbound_unreachable", "run_safe", "progress",
        )},
        "Compiler.Cursor.pause_resume": ("propext",),
    },
    "PsiVm": {
        "Compiler.Vm.manifest_at": ("propext", "Quot.sound"),
        **{f"Compiler.Vm.{name}": psi.CLASSICAL for name in (
            "fetch_exact", "available", "step_exact", "run_refines", "lazy_bound", "run_safe", "run_iff",
            "manifest_fetch", "manifest_available", "manifest_iff", "manifest_bound", "manifest_safe",
        )},
    },
    "PsiControl": {
        "Compiler.Control.unbound_iff": ("propext",),
        "Compiler.Control.provider_exact": ("propext",),
        "Compiler.Control.call_outcome": ("propext", "Quot.sound"),
        **{f"Compiler.Control.{name}": psi.CLASSICAL for name in (
            "inventory_ok", "start", "replay_safe", "all_runs",
            "changed_slot_refused", "paired_runs",
        )},
    },
    "PsiExitLinks": {
        **{f"Compiler.ExitLinks.{name}": ("propext", "Quot.sound") for name in (
            "exact_links", "functional", "site", "changed_host",
        )},
        "Compiler.ExitLinks.all_runs": psi.CLASSICAL,
        "Compiler.ExitLinks.paired_ids": psi.CLASSICAL,
    },
    "PsiExitBytes": {f"Compiler.ExitWire.{name}": psi.CLASSICAL
                     for name in ("agreement", "wrapping_sound")},
    "PsiExitOrigin": {
        **{f"Compiler.ExitOrigin.{name}": psi.CLASSICAL for name in (
            "origin", "unique", "all_runs", "coverage", "unsupported", "nonempty", "covered_runs",
        )},
        "Compiler.ExitOrigin.transfer": ("propext",),
    },
    "PsiServiceWire": {f"Compiler.ServiceWire.{name}": psi.CLASSICAL
                       for name in ("exact", "provider_pairs")},
    "PsiEntryNames": {f"Compiler.EntryNames.{name}": psi.CLASSICAL for name in (
        "exact", "malformed", "contiguous", "lookup_iff", "unique", "entry_member",
    )},
    "PsiCallSource": {"Compiler.CallSource.parse_exact": psi.CLASSICAL},
    "PsiSourceDigest": {f"Compiler.SourceDigest.{name}": ("propext", "Quot.sound")
                        for name in ("digest", "digest_size")},
    "PsiReceiver": {f"Compiler.Receiver.{name}": ("propext", "Quot.sound")
                    for name in ("exact", "transfer")},
    "PsiManifest": {f"Compiler.Manifest.{name}": psi.CLASSICAL
                    for name in ("exact", "lengths", "malformed")},
    "PsiCohort": {f"Compiler.Cohort.{name}": psi.CLASSICAL
                  for name in ("both", "checked", "stale", "sections", "all_runs", "roster", "missing", "complete", "paired")},
    "PsiCallGraph": {f"Compiler.CallGraph.{name}": psi.CLASSICAL
                     for name in ("exact", "changed", "action", "preserved", "paired")},
    "PsiSiteFields": {},
    "PsiSiteTerms": {},
    "PsiSiteContract": {},
    "PsiSiteOp": {},
    "PsiSiteCall": {f"Compiler.SiteWire.{name}": ("propext", "Quot.sound")
                    for name in ("call_target", "target_origin")},
    "PsiSiteTerminator": {},
    "PsiSiteBody": {},
    "PsiSitePrefix": {},
    "PsiSiteTables": {},
    "PsiSiteWire": {},
    "PsiSiteExecution": {f"Compiler.SiteWire.{name}": psi.CLASSICAL
                         for name in ("exact", "providers", "changed_provider", "unique", "refused",
                                      "moved", "fetch", "frames", "lazy_runs", "paired")},
    "PsiRustCursor": {f"Compiler.RustCursor.{name}": psi.CLASSICAL
                      for name in ("accepted", "exact", "operation", "terminator", "invalid", "rejected")},
    "PsiRustDispatch": {f"Compiler.RustCursor.{name}": psi.CLASSICAL
                        for name in ("split_fetch", "next_position", "fetch_exact", "step_exact", "reach_iff", "all_runs")},
    "PsiServiceBuild": {f"Compiler.ServiceBuild.{name}": psi.CLASSICAL
                        for name in ("owner_exact", "extract_exact", "services_exact")},
    "PsiServiceAdmission": {f"Compiler.ServiceAdmission.{name}": psi.CLASSICAL for name in (
        "publishes", "coverage", "same_owner", "mismatch", "candidates", "roster", "bad_roster", "unique", "site", "all_runs", "no_input",
    )},
    "PsiCliBuild": {f"Compiler.CliBuild.{name}": psi.CLASSICAL for name in ("exact", "changed")},
    "PsiCliAdmission": {"Compiler.CliBuild.insufficient": psi.CLASSICAL},
    "PsiCliStorage": {
        "Compiler.CliStorage.prefix_exact": psi.CLASSICAL,
        "Compiler.CliStorage.transfer": ("propext",),
        "Compiler.CliStorage.local_only": psi.CLASSICAL,
    },
    "PsiCliPlaces": {
        "Compiler.CliPlaces.append_exact": ("propext", "Quot.sound"),
        "Compiler.CliPlaces.no_overlap": (),
        **{f"Compiler.CliPlaces.{name}": psi.CLASSICAL for name in (
            "loan_exact", "copy_exact", "no_collapse", "retained", "copied_loan")},
    },
    "PsiCliServices": {f"Compiler.CliServices.{name}": psi.CLASSICAL for name in (
        "coverage", "nonwaiting", "recovery", "flags_bound", "accepted", "all_runs")},
    "PsiCliPlan": {f"Compiler.CliPlan.{name}": psi.CLASSICAL for name in (
        "service_partition", "exact", "lock_flags", "all_runs")},
    "PsiCliWire": {f"Compiler.CliWire.{name}": psi.CLASSICAL for name in ("exact", "unique")},
    "PsiArgumentCursor": {
        "Compiler.ArgumentCursor.invariant": ("propext", "Quot.sound"),
        "Compiler.ArgumentCursor.growth": psi.CLASSICAL,
        "Compiler.ArgumentCursor.read_bounds": psi.CLASSICAL,
        "Compiler.ArgumentCursor.read_prefix": psi.CLASSICAL,
        **{f"Compiler.ArgumentCursor.{name}": ("propext",)
           for name in ("Table.plan", "contention", "no_busy_error", "owner_step", "no_closed_wait")},
    },
    "PsiArgumentSerial": {f"Compiler.ArgumentCursor.{name}": psi.CLASSICAL
                          for name in ("decreases", "serial", "dispatch")},
    "PsiArgumentInstallation": {f"Compiler.ArgumentInstallation.{name}": psi.CLASSICAL
                                for name in ("exact", "changed")},
    "PsiPageLedger": {f"Compiler.PageLedger.{name}": psi.CLASSICAL
                      for name in ("prepend", "admitted", "no_closed_wait", "progress", "serial", "dispatch")},
    "PsiPageInstallation": {f"Compiler.PageInstallation.{name}": psi.CLASSICAL
                            for name in ("exact", "changed", "dispatch")},
    "PsiCliInstallation": {f"Compiler.CliInstallation.{name}": psi.CLASSICAL
                           for name in ("exact", "changed")},
    "PsiProviderSafety": {"Compiler.ProviderSafety.all_runs": psi.CLASSICAL},
    "PsiStorageWire": {f"Compiler.StorageWire.{name}": psi.CLASSICAL for name in ("exact", "unique")},
    "PsiStorageProvider": {f"Compiler.StorageProvider.{name}": psi.CLASSICAL
                           for name in ("exact", "refused", "host_call", "all_runs")},
    "PsiStorageInstallation": {f"Compiler.StorageInstallation.{name}": psi.CLASSICAL
                               for name in ("exact", "changed")},
    "PsiCliProvider": {f"Compiler.CliProvider.{name}": psi.CLASSICAL
                       for name in ("exact", "refused", "host_call", "all_runs")},
    "PsiCliSlots": {f"Compiler.CliSlots.{name}": psi.CLASSICAL for name in ("cli", "storage", "at_site")},
    "PsiCliBinding": {f"Compiler.CliBinding.{name}": psi.CLASSICAL
                      for name in ("covered", "no_wait", "at_pc", "exact", "all_runs")},
    "PsiCliLock": {f"Compiler.CliLock.{name}": psi.CLASSICAL for name in ("at_site", "reject_elf", "resolved", "exact")},
    "PsiCliRuns": {"Compiler.CliRuns.local_only": ("propext", "Quot.sound")},
    "PsiCliNumeric": {"Compiler.CliNumeric.local_only": psi.CLASSICAL},
    "PsiCliCode": {},
    "PsiCliSelection": {f"Compiler.CliSelection.{name}": psi.CLASSICAL for name in
                        ("exact", "origin", "unique")},
    "PsiCliInputs": {f"Compiler.CliInputs.{name}": psi.CLASSICAL for name in ("exact", "mismatch")},
    "PsiCliDescriptors": {
        "Compiler.CliDescriptors.unique": ("propext", "Quot.sound"),
        **{f"Compiler.CliDescriptors.{name}": psi.CLASSICAL
           for name in ("irreversible", "provenance", "reused", "output", "nonwaiting")}},
    "PsiCliInvocation": {f"Compiler.CliInvocation.{name}": psi.CLASSICAL for name in
                         ("forced", "admission", "refines", "enabled", "equivalent", "deadlock_free",
                          "realizes_iff", "received")},
    "PsiCliClosure": {"Compiler.CliClosure.settled": (), "Compiler.CliClosure.unique": ()},
    "PsiCliSupplies": {"Compiler.CliSupplies.exact": psi.CLASSICAL},
    "PsiCliOrdinary": {f"Compiler.CliOrdinary.{name}": psi.CLASSICAL for name in
                       ("before", "mandatory", "installed", "equivalent")},
    "PsiCliFlow": {f"Compiler.CliFlow.{name}": psi.CLASSICAL for name in
                   ("dominates", "reaches", "combine", "guards", "receiver", "refines",
                    "deadlock_free", "enabled")},
    "PsiCliMir": {f"Compiler.CliMir.{name}": psi.CLASSICAL for name in
                  ("verified", "checked", "producer_guard", "constructor", "ordinary")},
    "PsiCliProduction": {"Compiler.CliProduction.fixed": (),
                         **{f"Compiler.CliProduction.{name}": psi.CLASSICAL for name in
                            ("selection", "constructed", "before", "refines", "deadlock_free", "enabled")}},
    "PsiCliPreflightCheck": {},
    "PsiCliStreams": {"Compiler.CliStreams.operand": psi.CLASSICAL},
    "PsiCliDispatch": {"Compiler.CliDispatch.completion": psi.CLASSICAL},
    "PsiCliPreflight": {f"Compiler.CliPreflight.{name}": psi.CLASSICAL
                        for name in ("streams", "fetch", "bound", "all_runs")},
    "PsiCliRust": {f"Compiler.CliRust.{name}": psi.CLASSICAL
                   for name in ("exact", "replay_exact", "required", "paired", "all_runs", "provider_at")},
    "PsiCliFlock": {"Compiler.CliFlock.nonwaiting": psi.CLASSICAL},
    "PsiCliSnapshot": {f"Compiler.CliSnapshot.{name}": psi.CLASSICAL for name in ("ordered", "known", "unique", "grant_iff", "bound")},
    "PsiCliProduct": {f"Compiler.CliProduct.{name}": psi.CLASSICAL for name in ("roster", "classified", "exact", "mapped_exact", "local_runs")},
    "PsiRustService": {"Compiler.RustCursor.provider_at": psi.CLASSICAL},
    "PsiConstructionSource": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "project_exact", "extract_ordered", "extract_exact",
    )},
    "PsiConstructionProject": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "reviewed", "covered_file", "changed",
    )},
    "PsiConstructionNames": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "audit_exact", "names_exact", "marked_exact", "name_site", "name_unique", "swapped_id",
    )},
    "PsiConstructionLoops": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "loops_exact", "loops_cover",
    )},
    "PsiConstructionRuntime": {f"Compiler.RustCursor.{name}": psi.CLASSICAL for name in (
        "wait_step_iff", "wait_origin", "waits_iff", "first_wait_iff",
    )},
    "PsiConstructionSlots": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "slot_owner", "endpoint",
    )},
    "PsiConstructionGraph": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "graph_exact", "slots_exact", "aligned", "all_calls", "machines",
    )},
    "PsiConstructionAdmission": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "console", "accounted", "starts", "deadlock_free",
    )},
    "PsiConstructionSeparation": {f"Compiler.Construction.{name}": psi.CLASSICAL for name in (
        "required_tags", "needs_service", "no_neutral_copy",
    )},
    "PsiConstructionAdapter": {f"Compiler.Construction.Adapter.{name}": psi.CLASSICAL for name in (
        "exact", "selects", "pending",
    )},
    "PsiCallIsolation": {f"Compiler.CallIsolation.{name}": psi.CLASSICAL
                         for name in ("invariant", "reach_iff")},
    "PsiCallPackage": {f"Compiler.CallPackage.{name}": psi.CLASSICAL
                       for name in ("build_exact", "resolves", "complete")},
    "PsiCallAdmission": {f"Compiler.CallAdmission.{name}": psi.CLASSICAL
                         for name in ("publishes", "all_runs")},
    "PsiLoopSource": {
        **{f"Compiler.LoopSource.{name}": psi.CLASSICAL for name in (
            "exact", "reject", "closed", "unique_names",
        )},
        "Compiler.LoopSource.Resolved.unique": ("propext", "Quot.sound"),
    },
    "PsiLoopControl": {
        **{f"Compiler.LoopControl.{name}": psi.CLASSICAL for name in (
            "advance_sound", "verified", "preserved", "invariant",
        )},
        "Compiler.LoopControl.exposes_sound": ("propext",),
    },
    "PsiNeutralExecution": {
        "Compiler.NeutralExecution.check_iff": ("propext", "Quot.sound"),
        "Compiler.NeutralExecution.covered": ("propext", "Quot.sound"),
        "Compiler.NeutralExecution.invariant": psi.CLASSICAL,
    },
    "PsiLoopAdmission": {f"Compiler.LoopAdmission.{name}": psi.CLASSICAL for name in (
        "source", "publishes", "coverage", "unsupported", "all_runs", "paired",
    )},
    "PsiRebind": {
        "Compiler.Rebind.refresh_exact": ("propext", "Quot.sound"),
        "Compiler.Rebind.changed_bound": ("propext", "Quot.sound"),
        **{f"Compiler.Rebind.{name}": psi.CLASSICAL for name in (
            "component_refused", "active_body", "transport_step", "transport",
            "history_refines", "history_safe",
        )},
    },
    "PsiSelfProjection": {f"Compiler.SelfProjection.{name}": psi.CLASSICAL for name in (
        "agrees", "no_omission", "detects", "neutral_safe", "project_call", "handoff_row", "leaf_safe",
    )},
    "PsiRequestProduct": {
        "Compiler.RequestProduct.no_suspension": ("propext",),
        "Compiler.RequestProduct.neutral": psi.CLASSICAL,
        "Compiler.RequestProduct.deadlock_free": psi.CLASSICAL,
    },
    "PsiServiceLink": {f"Compiler.Service.{name}": psi.CLASSICAL for name in (
        "exit_exact", "emitted", "io_exact", "slot_exact", "selector_exact", "trap_last",
        "unique_span", "live_site",
    )},
    "PsiPublishedEffects": {f"Compiler.Publication.{name}": psi.CLASSICAL for name in (
        "compare_sound", "read_exact", "exact_effects", "no_effects", "resolved", "control_exact", "activation_exact",
    )},
    "PsiCompilerTargets": {
        **{f"Compiler.{name}": psi.CLASSICAL for name in (
            "ordinary_exact", "target_exclusion", "file_isolation", "target_known", "target_effect",
            "reviewed_exact", "wire_known", "routed_exact", "restricted",
            "target_routed", "wire_routed", "hardware_exact",
        )},
        "Compiler.screen_exact": ("propext", "Quot.sound"),
    },
}


HOST_MODULES = {"Workers": psi.MODULES["Workers"]} | {name: TARGETS[name] for name in (
    "PsiCompatibility", "PsiSerialDispatch", "PsiHostedAdmission", "PsiHostedExecution", "PsiHostedLink",
    "PsiHostedGate", "PsiProviderIdentity", "PsiGuestLoans", "PsiNativeInput", "PsiHostedRows", "PsiAtomicPolicy", "PsiMandatory", "PsiCallbackReview",
    "PsiSelfFetch", "PsiSelfBytes", "PsiSelfPublication", "PsiReopen", "PsiRequestIndex",
    "PsiDirectTransfer", "PsiPortableProvider",
    "PsiSavedOutput", "PsiScalarOutput", "PsiPortableBatch", "PsiWasmBytes", "PsiCliOutput",
    "PsiCertified", "PsiCursor", "PsiVm", "PsiControl", "PsiRebind",
    "PsiExitLinks", "PsiExitBytes", "PsiExitOrigin", "PsiServiceWire", "PsiEntryNames",
    "PsiCallSource", "PsiSourceDigest", "PsiReceiver", "PsiManifest", "PsiCohort", "PsiCallGraph", "PsiServiceBuild",
    "PsiSiteFields", "PsiSiteTerms", "PsiSiteContract", "PsiSiteOp", "PsiSiteCall", "PsiSiteTerminator",
    "PsiSiteBody", "PsiSitePrefix", "PsiSiteTables", "PsiSiteWire", "PsiSiteExecution", "PsiServiceAdmission",
    "PsiCliBuild", "PsiCliAdmission", "PsiCliServices", "PsiCliPlan", "PsiCliStorage", "PsiCliPlaces",
    "PsiArgumentCursor", "PsiArgumentSerial", "PsiArgumentInstallation",
    "PsiCliWire", "PsiCliInstallation", "PsiProviderSafety", "PsiCliProvider", "PsiPageLedger", "PsiPageInstallation",
    "PsiStorageWire", "PsiStorageProvider", "PsiStorageInstallation", "PsiCliSlots",
    "PsiCliBinding", "PsiCliLock", "PsiCliRuns", "PsiCliProduct", "PsiCliNumeric", "PsiCliSnapshot", "PsiCliFlock",
    "PsiRustCursor", "PsiRustDispatch", "PsiRustService",
    "PsiCliCode", "PsiCliSelection", "PsiCliStreams", "PsiCliDispatch", "PsiCliPreflight", "PsiCliInputs", "PsiCliRust",
    "PsiCliDescriptors", "PsiCliInvocation", "PsiCliClosure", "PsiCliSupplies", "PsiCliOrdinary",
    "PsiCliFlow", "PsiCliMir", "PsiCliProduction", "PsiCliPreflightCheck",
    "PsiConstructionSource", "PsiConstructionProject", "PsiConstructionNames", "PsiConstructionLoops",
    "PsiConstructionRuntime", "PsiConstructionSlots", "PsiConstructionGraph", "PsiConstructionAdmission",
    "PsiConstructionSeparation", "PsiConstructionAdapter", "PsiCallIsolation", "PsiCallPackage", "PsiCallAdmission",
    "PsiLoopSource", "PsiLoopControl", "PsiNeutralExecution", "PsiLoopAdmission",
)}


def check_boundary():
    pinned = {"PsiCompilerSource.lean", "PsiCompilerKernel.lean", "PsiCompilerTargetsCheck.lean"}
    for line in (SOURCE / "PSISYNC-V6.sha256").read_text().splitlines():
        digest, name = line.split()
        if name not in pinned or hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Review v6 source, audit or IO boundary: {name}")
        pinned.remove(name)
    if pinned:
        raise RuntimeError(f"Unreviewed v6 trust entries: {sorted(pinned)}")
    for module in (*MODULES, *TARGETS):
        source = (SOURCE / f"{module}.lean").read_text()
        if any(token in source for token in ("@[extern", "implemented_by", "unsafe def", "sorry")):
            raise RuntimeError(f"Review foreign code or proof escape in {module}")


def exercise(entry, env, out, omega=None):
    source, epoch, file, proposal = (out / name for name in
                                    ("main.omg", "generation", "application.v6", "proposal"))
    generation = bytes(range(16))
    epoch.write_bytes(generation)
    sample = (SOURCE / "examples" / "local_boolean.omg").read_bytes()
    source.write_bytes(sample)
    code = b"PSISYNC\x01\x01\x03\xac\x01\xad\x01\x06\0"
    proposal.write_bytes(code)

    def call(action, path=file, *args, ok=True, io=False):
        message = {"compile": "compiled", "run": "completed"}[action]
        expected = f"{message} (certified Omega source)" if ok else (
            "rejected (file I/O)" if io else "rejected (Omega synchronization contract)")
        response = verify.run([*entry, action, epoch, source, path, *args], cwd=SOURCE, env=env,
                              expected=(0,) if ok else (1,)).strip()
        if response != expected:
            raise RuntimeError(f"Unexpected v6 {action} result {response!r}")

    call("compile")
    call("run")
    valid = file.read_bytes()
    second = out / "validated.v6"
    call("compile", second, proposal)
    if second.read_bytes() != valid or not valid.endswith(code):
        raise RuntimeError("The independently supplied worker must survive publication exactly")
    call("compile", ok=False, io=True)
    call("run", out / "missing", ok=False, io=True)
    for changed in (b"", code, valid[:-1], valid + b"\0", valid[8:],
                    valid[:8] + bytes([valid[8] ^ 1]) + valid[9:],
                    valid[:-5] + bytes([2]) + valid[-4:]):
        file.write_bytes(changed)
        call("run", ok=False)
    file.write_bytes(valid)
    epoch.write_bytes(bytes(16))
    call("run", ok=False)
    epoch.write_bytes(generation)
    refused = out / "refused"
    for bad in (code[:-1], code + b"\0", code.replace(b"\xac\1", b"\xac\2"),
                b"PSISYNC\1\1\2\xac\1\6\0", b"PSISYNC\1\1\1\6\0", valid):
        proposal.write_bytes(bad)
        call("compile", refused, proposal, ok=False)
    # No accepted program may be smuggled through a valid prefix.
    for bad in (sample + b"machine extra() {}\n", sample + b"\xff", sample + b"/*",
                sample.replace(b"true);", b"false);"), sample.replace(b"Publish", b"Receive"),
                sample.replace(b"load(Receive)", b"load(NoOrdering)"),
                sample.replace(b"done()", b"bad()", 1), sample.replace(b"@cell", b"@other"),
                sample.replace(b"publish(@cell, true);", b""),
                sample.replace(b"publish(@cell, true);", b"publish(@cell, true);" * 63)):
        source.write_bytes(bad)
        call("compile", refused, ok=False)
    if refused.exists():
        raise RuntimeError("A rejected compilation created output")
    source.write_bytes(sample + b"// same lowering, different source\n")
    call("run", ok=False)
    call("compile", out / "equivalent.v6")
    multiple = sample.replace(b"publish(@cell, true);",
                              b"cell.value.store(true, Publish); publish(@cell, true);")
    source.write_bytes(multiple)
    call("compile", out / "multiple.v6")
    call("run", out / "multiple.v6")
    source.write_bytes(sample.replace(b"publish(@cell, true);", b"publish(@cell, true);" * 61))
    call("compile", out / "limit.v6")
    call("run", out / "limit.v6")
    print("V6 source, translation, admission, identity and execution checks passed.", flush=True)
    if omega is not None:
        measure(entry, env, out, omega, epoch)


def measure(entry, env, out, omega, epoch):
    register = json.loads((SOURCE / "PSISYNC-V6.json").read_text())
    vocabulary = (omega / "source/subsystems/compiler/psi/psi.omg").read_text()
    names = set(re.findall(r"^public const OP_((?:LOCK_|SIGNAL_|IRQ_|TASK_|ACT_|ATOMIC_|SYNC_)[A-Z_]+|PARK):",
                           vocabulary, re.MULTILINE))
    if names != set(register["operations"]):
        raise RuntimeError(f"Review synchronization vocabulary: {names ^ set(register['operations'])}")
    routes = register["routes"]
    trust = register["trusted"]
    if len(trust) != 8 or len(set(trust)) != len(trust):
        raise RuntimeError("Review v6 trust register changes")
    restricted = list(register["operations"].values()).count("restricted")
    print(f"V6 coverage among {len(names)} reviewed Psi tags: "
          f"{list(register['operations'].values()).count('full')} full, "
          f"{restricted} restricted ({100 * restricted/len(names):.2f}%). "
          f"Outside v6: {list(routes.values()).count('outside')}/{len(routes)} reviewed route families. "
          f"Trusted component groups: {len(trust)}.", flush=True)
    measure_sources(entry, env, out, omega, epoch, register)


def measure_sources(entry, env, out, omega, epoch, register):
    """Keep the strict source inventory usable across compiler vocabulary changes."""
    for corpus in ("programs", "spec", "application"):
        root = omega / ("source" if corpus == "application" else "samples") / corpus
        files = sorted(path for path in root.rglob("main.omg")
                       if corpus != "application" or "tests" not in path.relative_to(root).parts)
        if not files:
            raise RuntimeError(f"Missing {corpus} corpus")
        manifest = out / f"{corpus}.files"
        manifest.write_text("".join(f"{path}\n" for path in files))
        report = verify.run([*entry, "measure", epoch, manifest], cwd=SOURCE, env=env)
        admitted = [Path(line).relative_to(omega).as_posix() for line in report.splitlines()]
        print(f"V6 {root.relative_to(omega)}: {len(admitted)}/{len(files)} certified "
              f"({100 * len(admitted)/len(files):.2f}%).", flush=True)
        if admitted != register["certified"][corpus]:
            raise RuntimeError(f"Review v6 admission changes for {corpus}: {admitted}")


def review_cli(lean, env, omega):
    """Inspect declarations only. This cannot authorize a launch or change corpus counts."""
    print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCliBuildCheck.lean",
                      "--survey", (omega / HOSTED_MAIN).parent], cwd=SOURCE, env=env).strip(), flush=True)


def check(lean, check_theorems, args, *, build=False, sources_only=False):
    if len(args) != (2 if build else 1):
        raise ValueError("Use --psi-compiler OMEGA, --psi-source-measure OMEGA or --psi-build-compiler OMEGA NEW-HOST")
    psi_native.check_baseline()
    check_boundary()
    modules = {**psi.MODULES, **psi_nested.MODULES, **psi_production.MODULES, **MODULES}
    if sources_only:
        modules["PsiCliBuild"] = TARGETS["PsiCliBuild"]
    with psi_extension.checked_host(lean, check_theorems, modules, "PsiCompilerKernel",
                                    build=build) as (out, env, entry):
        omega = Path(args[0]).resolve(strict=True)
        if sources_only:
            exercise(entry, env, out)
            print("Measuring the restricted v6 source language only. No producer or host credit.")
            register = json.loads((SOURCE / "PSISYNC-V6.json").read_text())
            review_cli(lean, env, omega)
            measure_sources(entry, env, out, omega, out / "generation", register)
            return
        exercise(entry, env, out, omega)
        if build:
            psi_extension.publish(entry[0], Path(args[1]))


def projection(text):
    lines = [line for line in text.splitlines() if line.startswith("psisync-")]
    if len(lines) != 1 or not lines[0].startswith("psisync-v6.1 report "):
        raise ValueError("Expected exactly one ordinary synchronization projection")
    return lines[0].partition(" scope=")[0]


def control_projection(lines):
    controls = [line for line in lines if line.startswith("psi control-v1 ")]
    if len(controls) != 1:
        raise ValueError("Expected one closed Psi control projection")
    return controls[0]


def machine_entry(inspection):
    roots = re.findall(r"^psi selected_machine=artifact entry=Some\(Machine\(MachineId\(([0-9]+)\)\)\)$",
                       inspection, re.MULTILINE)
    if len(roots) != 1 or int(roots[0]) == 0:
        raise ValueError("Expected one machine entry from whole-artifact inspection")
    return roots[0]


def provider_snapshots(lean, check_theorems, args, *, receiver=False):
    """Audit ordinary Linux CLI service snapshots without launching a program or granting a slot."""
    stride = 7 if receiver else 4
    if len(args) < 2 + stride or (len(args) - 2) % stride:
        if receiver:
            raise ValueError("Usage: --psi-dispatch --cli-receiver OMEGA TARGET "
                             "BUILD PUBLISHED INSPECTION DIRECT_DIR SAVED_DIR LOCK APPROVED_BLAKE3 [...]")
        raise ValueError("Usage: --psi-dispatch --cli-provider OMEGA TARGET "
                         "BUILD PUBLISHED INSPECTION RETAINED_DIR [...]")
    omega = Path(args[0]).resolve(strict=True)
    sdk = Path(os.environ.get("OMEGA_LIBRARY_ROOT", omega / "source/library"))
    if not sdk.is_absolute():
        raise ValueError("Expected an absolute SDK path")
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck") as (
            out, env, _):
        entry = replay_entry(lean, env, out)
        if receiver:
            print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiReceiverCheck.lean"],
                              cwd=SOURCE, env=env).strip(), flush=True)
            print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCliLockCheck.lean",
                              Path(args[7]).resolve(strict=True)], cwd=SOURCE, env=env).strip(), flush=True)
            print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiSelfPublicationCheck.lean",
                              "--receiver", omega], cwd=SOURCE, env=env).strip(), flush=True)
        for i in range(2, len(args), stride):
            build, image, inspection, retained = (Path(p).absolute() for p in args[i:i+4])
            text = inspection.read_text()
            if machine_entry(text) != "1":
                raise ValueError("CLI service profile requires entry 1")
            rows, code = out / "rows", out / "code"
            rows.write_text(projection(text) + "\n")
            code.write_text(control_projection(text.splitlines()) + "\n")
            options = []
            if receiver:
                saved, lock = (Path(p).resolve(strict=True) for p in args[i+4:i+6])
                if saved.samefile(retained):
                    raise ValueError("Expected independent direct and saved installations")
                options = [saved, lock, args[i+6]]
            result = verify.run([*entry, "--cli-provider-review", omega, sdk, build, args[1],
                                 image, rows, code, retained, *options], cwd=SOURCE, env=env)
            print(result.strip(), flush=True)
            print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCliProviderCheck.lean",
                              build, image], cwd=SOURCE, env=env).strip(), flush=True)


def receiver_sources(lean, env, out, omega):
    """Run the full host inventory at the same revision as the launch."""
    sdk = omega / "source/library"
    psi_cli_host.review(omega, sdk, hosted=True)
    run = [lean, "-DwarningAsError=true", "--run"]
    for command in (["PsiArgumentCheck.lean", "--hosted", omega, sdk],
                    ["PsiCliStorageCheck.lean", omega]):
        print(verify.run([*run, *command], cwd=SOURCE, env=env).strip(), flush=True)
    wire = omega / "source/subsystems/compiler/psi/artifact/wire/codecs/sections/structure"
    review_self_publication(lean, env, out, omega, wire / "machine_body_catalog.omg", hosted=True)
    cli_runtime_controls(lean, env, out, omega, typed=True)
    output = verify.run([*run, "PsiCliOutputCheck.lean", "--hosted", omega], cwd=SOURCE, env=env)
    psi_cli_host.check_output(output, hosted=True)
    psi_cli_host.review(omega, sdk, hosted=True, report=True)


def publication_review(lean, check_theorems, args, *, snapshot=False):
    """Audit a reviewed CLI publication, a saved installation, or the entire pair."""
    if snapshot:
        if len(args) not in (5, 7) or not re.fullmatch("[0-9a-f]{64}", args[2]):
            raise ValueError("Usage: --psi-dispatch --cli-snapshot IMAGE LOCK APPROVED_BLAKE3 INSPECTION SAVED_DIR [DIRECT_DIR OMEGA]")
        inspection = Path(args[3]).read_text()
        if machine_entry(inspection) != "1":
            raise ValueError("Expected the CLI publication entry")
        saved = Path(args[4]).resolve(strict=True)
        direct = [Path(args[5]).resolve(strict=True)] if len(args) == 7 else []
        if direct and direct[0].samefile(saved):
            raise ValueError("Expected separate direct and saved installations")
        if direct:
            omega = Path(args[6]).resolve(strict=True)
            psi_cli_host.review_launch(omega)
    elif len(args) != 3 or not re.fullmatch("[0-9a-f]{64}", args[2]):
        raise ValueError("Usage: --psi-dispatch --cli-publication IMAGE LOCK APPROVED_BLAKE3")
    image, lock = (Path(p).resolve(strict=True) for p in args[:2])
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck",
                                    build=snapshot) as (out, env, entry):
        approved = out / "approved"
        approved.write_bytes(bytes.fromhex(args[2]))
        if snapshot:
            rows, code = out / "rows", out / "code"
            rows.write_text(projection(inspection) + "\n")
            code.write_text(control_projection(inspection.splitlines()) + "\n")
            if direct:
                declarations = [lean, "-DwarningAsError=true", "--run", "PsiCliBuildCheck.lean",
                                (omega / HOSTED_MAIN).parent]
                print(verify.run(declarations, cwd=SOURCE, env=env).strip(), flush=True)
                receiver_sources(lean, env, out, omega)
            paths = [*direct, omega] if direct else []
            result = verify.run([*entry, "--cli-snapshot", image, rows, code, saved, lock, approved, *paths],
                                cwd=SOURCE, env=env)
            if direct:
                verify.run(declarations, cwd=SOURCE, env=env)
                files = psi_cli_host.review_launch(omega)
                print(f"cli-launch inputs={files} declarations=checked", flush=True)
            print(result.strip(), flush=True)
            return
        print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCliProductCheck.lean",
                          image, lock, approved], cwd=SOURCE, env=env).strip(), flush=True)


def admission_review(lean, check_theorems, args):
    """Check the hosted image with no inspector input, VM dump or captured execution."""
    if len(args) != 4 or not re.fullmatch("[0-9a-f]{64}", args[3]):
        raise ValueError("Usage: --psi-dispatch --cli-admission OMEGA IMAGE LOCK APPROVED_BLAKE3")
    omega, image, lock = (Path(p).resolve(strict=True) for p in args[:3])
    check_boundary()
    psi_cli_host.review_launch(omega)
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck",
                                    build=True) as (out, env, entry):
        receiver_sources(lean, env, out, omega)
        approved = out / "approved"
        approved.write_bytes(bytes.fromhex(args[3]))
        result = verify.run([*entry, "--cli-admission", omega, image, lock, approved],
                            cwd=SOURCE, env=env)
        psi_cli_host.review_launch(omega)
        print(result.strip(), flush=True)


def check_dispatch(lean, check_theorems, args):
    if args[:1] == ["--cli-admission"]:
        return admission_review(lean, check_theorems, args[1:])
    if args[:1] == ["--cli-snapshot"]:
        return publication_review(lean, check_theorems, args[1:], snapshot=True)
    if args[:1] == ["--cli-publication"]:
        return publication_review(lean, check_theorems, args[1:])
    if args[:1] == ["--cli-receiver"]:
        return provider_snapshots(lean, check_theorems, args[1:], receiver=True)
    if args[:1] == ["--cli-provider"]:
        return provider_snapshots(lean, check_theorems, args[1:])
    if len(args) not in (2, 5, 7):
        raise ValueError("Usage: --psi-dispatch REPORT DISPATCH "
                         "[ENTRY PUBLISHED INSTALLED [SECOND_DISPATCH SECOND_INSTALLED]]")
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck") as (
            out, env, entry):
        rows = out / "rows"
        rows.write_text(projection(Path(args[0]).read_text()) + "\n")
        images = [args[2], *(Path(path).resolve() for path in args[3:])] if len(args) > 2 else []
        print(verify.run([*entry, rows, Path(args[1]).resolve(), *images], cwd=SOURCE, env=env).strip())


def publish_sample(omega, compiler, reader, main, directory, seconds, *, control=False,
                   compiler_env=None, limit=None):
    """Build in a private directory and inspect only this invocation's output."""
    import subprocess
    import tempfile

    build = main.with_name("build.omg")
    with tempfile.TemporaryDirectory(dir=directory) as stage:
        artifact = Path(stage) / "image.psi"
        cmd = [compiler, *(["build"] if build.is_file() else []),
               "--emit-psi", artifact, *(["--max-psi-output-bytes", str(limit)] if limit else []),
               "--target", "linux_x86_64",
               (build if build.is_file() else main).relative_to(omega)]
        for action, args in (("compile", cmd), ("inspect", [reader, "psi", "inspect",
                                                           "--artifact", artifact])):
            with tempfile.TemporaryFile(dir=stage) as output:
                try:
                    result = subprocess.run(args, cwd=omega, env=compiler_env, timeout=seconds, stdin=subprocess.DEVNULL,
                                            stdout=output, stderr=subprocess.STDOUT)
                except subprocess.TimeoutExpired:
                    return action + "-timeout", ""
                output.seek(0)
                if result.returncode:
                    reason = output.read(1024).decode(errors="replace").strip().split("\n", 1)[0]
                    return f"{action}-error", reason
                if action == "inspect":
                    lines = [line.decode().strip() for line in output
                             if line.startswith((b"psisync-", b"psi control-v1 ", b"psi selected_machine="))]
                    if control:
                        (directory / "published.entry").write_text(machine_entry("\n".join(lines)))
                        (directory / "published.control").write_text(control_projection(lines))
                    lines = [line for line in lines if line.startswith("psisync-")]
                    if len(lines) != 1:
                        raise RuntimeError(f"Expected one report from {main}, got {len(lines)}")
                    # Keep the independent publication. An equal tag map
                    # or a second copy of the installed file is insufficient.
                    issued = (directory / "images" / main.relative_to(omega)).with_suffix(".psi")
                    issued.parent.mkdir(parents=True, exist_ok=True)
                    artifact.rename(issued)
                    return "report", lines[0]


def classify_corpus(entry, env, out, records):
    """Classify whole maps in bounded batches. Never count a failed build as neutral."""
    records = list(records)
    results = {}
    if len({name for name, _, _ in records}) != len(records):
        raise ValueError("Duplicate corpus entry")
    stages = {"report", "compile-error", "compile-timeout", "inspect-error", "inspect-timeout"}
    if any(status not in stages for _, status, _ in records):
        raise ValueError("Unknown corpus stage")
    good = [(name, data) for name, status, data in records if status == "report"]
    manifest = out / "batch.rows"
    for start in range(0, len(good), 24):
        batch = good[start:start + 24]
        manifest.write_text("".join(projection(data) + "\n" for _, data in batch))
        groups = verify.run([*entry, manifest], cwd=SOURCE, env=env).splitlines()
        for (name, data), group in zip(batch, groups, strict=True):
            codes = frozenset(bytes.fromhex(data.partition(" map=")[2].partition(" scope=")[0])) - {0}
            results[name] = (group, sorted(codes))
    for name, status, data in records:
        group, codes = results.get(name, (status, None))
        yield {"source": name, "first": group, "tags": codes,
               **({"diagnostic": data} if status != "report" else {})}


def coverage(register, cohorts):
    """Keep ordinary compatibility and the independently reviewed v6 register separate."""
    operations = Counter(register["operations"].values())
    routes = Counter(register["routes"].values())
    result = {
        "reviewed_operations": len(register["operations"]),
        "restricted": operations["restricted"], "full": operations["full"],
        "mandatory_families": routes["mandatory"], "outside": routes["outside"],
        "strict_trust_groups": len(register["trusted"]),
    }
    for corpus, groups in cohorts.items():
        names = {g["source"] for g in groups}
        if len(names) != len(groups) or not names:
            raise ValueError(f"Duplicate or missing entries in {corpus}")
        first = Counter(g["first"] for g in groups)
        sets = Counter(tuple(g["tags"]) for g in groups if g["tags"] is not None)
        strict = set(register["certified"][corpus])
        if not strict.issubset(names):
            raise ValueError(f"Missing reviewed entries in {corpus}")
        result[corpus] = {
            "total": len(names), "inspected": sum(sets.values()),
            "neutral_maps": first["no-projected-effects"],
            "registered_v6_sources": len(strict),
            "registered_v6_percent": round(100 * len(strict) / len(names), 2),
            "first_outcomes": dict(first.most_common()),
            "exact_tag_sets": [{"tags": list(tags), "count": count}
                               for tags, count in sets.most_common()],
        }
    return result


def write_coverage(directory, register, cohorts):
    """Keep a diffable inventory even when individual launches cannot be prepared."""
    import csv

    summary = coverage(register, cohorts)
    (directory / "coverage.json").write_text(json.dumps(summary, indent=2) + "\n")
    with (directory / "workloads.tsv").open("w", newline="") as output:
        table = csv.writer(output, delimiter="\t", lineterminator="\n")
        table.writerow(("source", "first_outcome", "nonzero_tags", "v6_source_certified"))
        for corpus in sorted(cohorts):
            strict = set(register["certified"][corpus])
            for row in sorted(cohorts[corpus], key=lambda item: item["source"]):
                tags = row["tags"]
                values = "unavailable" if tags is None else ",".join(map(str, tags)) or "none"
                name = row["source"]
                table.writerow((name, row["first"], values, "yes" if name in strict else "no"))


def check_corpus(lean, check_theorems, args):
    """Measure compatibility of real publications separately from v6 source parsing."""
    from concurrent.futures import ThreadPoolExecutor

    if len(args) != 2:
        raise ValueError("Usage: --psi-corpus OMEGA NEW_DIRECTORY")
    omega, directory = (Path(path).resolve() for path in args)
    reader = Path(os.environ["PSISYNC_OMEGA_BIN"]).resolve(strict=True)
    compiler = Path(os.environ.get("PSISYNC_PUBLISHER", reader)).resolve(strict=True)
    directory.mkdir()
    register = json.loads((SOURCE / "PSISYNC-V6.json").read_text())
    cohorts = {}
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck") as (
            out, env, entry):
        for corpus in ("programs", "application"):
            app = corpus == "application"
            root = omega / ("source" if app else "samples") / corpus
            files = sorted(p for p in root.rglob("main.omg")
                           if not app or "tests" not in p.relative_to(root).parts)
            if not files:
                raise ValueError(f"Missing {corpus} corpus")

            def measure_one(main):
                return (main.relative_to(omega).as_posix(),
                        *publish_sample(omega, compiler, reader, main, directory, 440 if app else 90))

            records = []
            with (directory / f"{corpus}.jsonl").open("x") as log, \
                    ThreadPoolExecutor(max_workers=1 if app else 2) as pool:
                for record in pool.map(measure_one, files):
                    records.append(record)
                    print(json.dumps(record), file=log, flush=True)
            groups = list(classify_corpus(entry, env, out, records))
            (directory / f"{corpus}.groups.json").write_text(json.dumps(groups, indent=2) + "\n")
            print(f"{corpus} first outcomes: {dict(Counter(g['first'] for g in groups).most_common())}")
            sets = Counter(tuple(g["tags"]) for g in groups if g["tags"] is not None)
            print(f"{corpus} tag sets: {dict(sets.most_common())}", flush=True)
            cohorts[corpus] = groups
    write_coverage(directory, register, cohorts)


def launch_failure(status, diagnostic):
    """Keep entry selection and host availability separate from policy refusal."""
    if status != 200:
        return f"launch-error-{status}"
    detail = re.search(rb"Psi synchronization admission refused machine [0-9]+, "
                       rb"tag ([0-9]+), fact ([0-9]+)", diagnostic)
    if detail:
        tag, fact = map(int, detail.groups())
        return f"refused-{tag}-{fact}"
    if b"Psi synchronization admission refused" in diagnostic:
        return "refused"
    if (b"calling policy execution:" in diagnostic and
            b"unreviewed synchronization in executable Psi" in diagnostic):
        return "refused-calling-policy"
    if b"has no provider on target" in diagnostic:
        return "missing-provider"
    if b"has no unique checked entry contract" in diagnostic:
        return "no-unique-entry"
    if b"no trusted host implementation matches boundary" in diagnostic:
        return "no-host-implementation"
    return "unavailable"


def roster_controls(stage, replay, env, rows, control, vm, captures):
    """Change all descriptions together while keeping both images and receipts fixed."""
    report = rows.read_text().strip()
    sites = control.read_text().strip()
    lowered = vm.read_text().strip()
    dispatch = captures[0].read_text().strip()
    if (dispatch != captures[1].read_text().strip() or not sites.startswith("psi control-v1 1:1:0/1,u;")
            or not lowered.startswith("psi vm-v1 1:1/u;") or " entry=1 graph=1:0," not in dispatch):
        raise RuntimeError("Expected a neutral entry and dormant machines on both launches")

    def reject(summary, code, manifest, graph, reason="machine directory"):
        changes = {}
        for path, text in ((rows, summary), (control, code), (vm, manifest),
                           (captures[0], graph), (captures[1], graph)):
            changed = stage / f"roster-{len(changes)}"
            changed.write_text(text)
            changes[path] = changed
        if not changes.keys() <= set(replay):
            raise RuntimeError("The roster control lost an input")
        command = [changes.get(arg, arg) for arg in replay]
        result = verify.run(command, cwd=SOURCE, env=env, expected=(1,))
        if f"Unsupported or mismatched Psi {reason}" not in result:
            raise RuntimeError(f"Unexpected {reason} refusal: {result}")

    reject("psisync-v6.1 report rows=1 obligations=0 first_row=0 first_tag=0 layout=1:0 map=00",
           "psi control-v1 1:1:0/1,u", "psi vm-v1 1:1/u",
           "psisync-v6.4 dispatch entry=1 graph=1:0 pairs=0000")
    count = sites.count(";") + 1
    n = len(report.split(" map=")[1]) // 2
    extra = f",{count+1}:{n}"
    reject(report.replace(f" rows={n} ", f" rows={n+1} ").replace(" map=", extra + " map=") + "00",
           sites + f";{count+1}:1:0/1,u", lowered + f";{count+1}:1/u",
           dispatch.replace(" pairs=", extra + " pairs=") + "0000")
    print(f"Refused coordinated reductions to one machine and expansion to {count+1} from {count}.",
          flush=True)

    # Keep the entire directory, sizes, VM, identities and images. Change
    # the same dormant call in every report that supplies a destination.
    for old, new in (("2:1:3", "2:1:4"), ("3:5:4:5:6", "3:5:5:4:6"), ("8:76:6:11:6", "8:76:6:11:11")):
        caller, _, *before = old.split(":")
        after = iter(new.split(":")[2:])
        parts = sites.split(";")
        body = parts[int(caller) - 1]
        if (not body.startswith(f"{caller}:") or re.findall(r",c:(\d+)", body) != before or
                any(text.count(f",{old},") != 1 for text in (report, dispatch))):
            raise RuntimeError(f"Missing dormant call control for machine {caller}")
        parts[int(caller) - 1] = re.sub(r",c:\d+", lambda _: f",c:{next(after)}", body)
        reject(report.replace(f",{old},", f",{new},"), ";".join(parts), lowered,
               dispatch.replace(f",{old},", f",{new},"), "call targets")
    print("Refused coordinated call replacement, reordering and changed multiplicity.", flush=True)

    # A generic VM instruction does not say where the call is. Even
    # the correct sequence of call targets can hide a different block.
    body = "2:1:0/1,l,c:3,j:1:2/2,r"
    if sites.split(";")[1] != body or lowered.split(";")[1] != "2:1/g,g,g/g":
        raise RuntimeError("Missing generic dispatch control")
    for edited in ("2:1:0/1,c:3,l,j:1:2/2,r", "2:1:0/1,l,c:3,j:1:1/2,r",
                   "2:1:0/1,l,c:3,j:1:2/2,a", "2:2:0/1,l,c:3,j:1:2/2,r"):
        changed_vm = lowered.replace(";2:1/g,g,g/g;", ";2:2/g,g,g/g;") if edited.startswith("2:2:") else lowered
        reject(report, sites.replace(body, edited, 1), changed_vm, dispatch, "machine bodies")
    print("Refused moved call, redirected jump, changed return and coordinated entry block.", flush=True)


def identity_controls(replay, env, captures):
    """All other installation, dispatch and control inputs stay fixed."""
    first, second = (path.with_name("psi.identity") for path in captures)
    direct, saved = first.read_bytes(), second.read_bytes()

    def reject(reason="Unsupported or mismatched Psi publication identity"):
        result = verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
        if reason not in result:
            raise RuntimeError(f"Unexpected identity refusal: {result}")

    try:
        # Agreement between launches cannot substitute for the published bytes.
        for offset in (0, 2, 34, 65):
            changed = bytearray(direct)
            changed[offset] ^= 1
            first.write_bytes(changed)
            reject()
            second.write_bytes(changed)
            reject()
            second.write_bytes(saved)
        first.write_bytes(direct)
        for damaged in (b"", saved[:-1], saved + b"\0"):
            second.write_bytes(damaged)
            reject()
        second.rename(second.with_suffix(".held"))
        reject("Missing Psi publication identity")
    finally:
        first.write_bytes(direct)
        if second.with_suffix(".held").exists():
            second.with_suffix(".held").rename(second)
        second.write_bytes(saved)
    if f" {PUBLICATION_CHECKS} " not in verify.run(replay, cwd=SOURCE, env=env):
        raise RuntimeError("Missing restored publication result")
    print("Refused 12 missing, stale or malformed publication identity cases.", flush=True)


def installed_sample(omega, binary, entry, env, stage, source, prior, published, seconds, *,
                     split=False, control=False, calls=False, services=False, loops=False,
                     construction=False):
    """Compare both launches to the independent publication, without guest traces."""
    import shutil
    import subprocess
    import tempfile

    if construction and not services:
        raise ValueError("Construction requires service installation")
    if (calls or services or loops) and not (split and control):
        raise ValueError("Source checking requires paired control replay")
    if sum((calls, services, loops)) > 1:
        raise ValueError("Source profiles are disjoint")
    if not published.is_file() or not published.stat().st_size:
        raise ValueError(f"Missing independent publication for {source}. Refresh the census.")

    def measure(program, root, mode):
        scratch = root / mode
        scratch.mkdir()
        guest = scratch / "empty"
        guest.mkdir()
        run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
        run = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64",
                              "--run-directories-readonly", f"{guest}::/",
                              "--psi-work-budget", "1", program], cwd=omega, env=run_env,
                             capture_output=True, stdin=subprocess.DEVNULL, timeout=seconds)
        witnesses = list(scratch.glob("*/psi.dispatch"))
        artifacts = list(scratch.glob("*/program.oterm"))
        if len(witnesses) > 1 or len(artifacts) > 1:
            raise RuntimeError(f"Ambiguous {mode} observation: {source}")
        image = root / "image.psi"
        if artifacts:
            [retained] = artifacts
            if retained.read_bytes() != published.read_bytes():
                raise RuntimeError(f"{mode} invocation changed the published executable: {source}")
            if mode == "direct":
                # Only attempt reload when an actual direct image exists.
                shutil.copyfile(retained, image)
        if not witnesses:
            if run.returncode == 0:
                raise RuntimeError(f"Unobserved successful {mode} launch: {source}")
            return launch_failure(run.returncode, run.stderr)
        [dispatch] = witnesses
        if not artifacts or retained != dispatch.with_name("program.oterm"):
            raise RuntimeError(f"Missing {mode} image for dispatch: {source}")
        if run.returncode < 0 or b"Psi synchronization admission refused" in run.stderr:
            raise RuntimeError(f"Ambiguous {mode} admission result: {source}")
        if split and dispatch.stat().st_size == 0:
            return "uncertified"
        scan = subprocess.run([binary, "psi", "inspect", "--artifact", retained],
                              stdin=subprocess.DEVNULL, cwd=omega, env=run_env, check=True,
                              capture_output=True, text=True, timeout=seconds)
        actual = projection(scan.stdout)
        if actual != projection(prior):
            raise RuntimeError(f"Rebuild changed the projection for {source}. Refresh the census.")
        report = scratch / "report"
        report.write_text(actual + "\n")
        # A fresh independent replay can select another offered provider.
        # Give paired credit only for the same installed graph.
        first = root / "direct.dispatch"
        pair = split and mode == "saved" and first.is_file()
        extra = [first, image] if pair else []
        options = []
        if control:
            issued = stage / "published.control"
            if control_projection(scan.stdout.splitlines()) != issued.read_text():
                raise RuntimeError(f"{mode} changed executable control for {source}")
            manifest = dispatch.with_name("psi.vm")
            if mode == "direct":
                shutil.copyfile(manifest, root / "direct.vm")
            elif manifest.read_bytes() != (root / "direct.vm").read_bytes():
                raise RuntimeError(f"Changed indexed translation on reload: {source}")
            options = ["--control", issued, manifest]
            if calls:
                options = ["--call-source", (omega / source).parent, *options]
            if loops:
                options = ["--loop-source", (omega / source).parent, *options]
            if services:
                options = ["--service-build", omega / build, *options]
        result = verify.run([*entry, *options, report, dispatch, machine_entry(scan.stdout),
                             published, retained, *extra], cwd=SOURCE, env=env)
        if services and construction != (" construction-waits=checked " in result):
            raise RuntimeError(f"Unexpected Construction blocking graph status: {source}")
        if services and not result.strip().endswith(" service-build=checked exit-bytes=checked control=checked"):
            raise RuntimeError(f"Missing Build service agreement: {source}")
        if loops and not result.strip().endswith(" boundary-table=empty loop-source=checked control=checked"):
            raise RuntimeError(f"Missing local-loop agreement: {source}")
        if calls and not result.strip().endswith(" source=checked control=checked"):
            raise RuntimeError(f"Missing source-to-control agreement: {source}")
        evidence = " exit-bytes=checked " if " exits=" in actual else " boundary-table=empty "
        if control and evidence not in result:
            raise RuntimeError(f"Missing executable boundary check: {source}")
        if control and not result.strip().endswith(" control=checked"):
            raise RuntimeError(f"Missing independent control result: {source}")
        if not result.startswith("serial-pair rows=" if pair else "serial-installation rows="):
            raise RuntimeError(f"Missing independent dispatch result: {source}")
        if control and f" {PUBLICATION_CHECKS} " not in result:
            raise RuntimeError(f"Missing publication identity agreement: {source}")
        if split and mode == "direct":
            shutil.copyfile(dispatch, first)
            if control:
                shutil.copyfile(dispatch.with_name("psi.identity"), image.with_name("psi.identity"))
        return "checked"

    with tempfile.TemporaryDirectory(dir=stage) as folder:
        root = Path(folder)
        build = source.with_name("build.omg")
        try:
            direct = measure(build if (omega / build).is_file() else source, root, "direct")
        except subprocess.TimeoutExpired:
            return "timeout", "no-image"
        if not (root / "image.psi").is_file():
            return direct, "no-image"
        try:
            return direct, measure(root / "image.psi", root, "saved")
        except subprocess.TimeoutExpired:
            return direct, "timeout"


def installation_summary(rows):
    """Attribute each failure to the earliest failed stage, with an all-input denominator."""
    counts, direct, saved, joint = (Counter() for _ in range(4))
    seen = set()
    for source, publication, launch, reload in rows:
        if source in seen:
            raise ValueError(f"Duplicate installation result for {source}")
        seen.add(source)
        direct[launch] += 1
        saved[reload] += 1
        joint[launch, reload] += 1
        published = publication.startswith("obligation-") or publication == "no-projected-effects"
        if published != (launch != "no-report") or published != (reload != "no-report"):
            raise ValueError(f"Inconsistent publication outcome for {source}")
        if not published:
            counts[f"publication/{publication}"] += 1
        elif launch != "checked":
            counts[f"direct/{launch}"] += 1
        elif reload != "checked":
            counts[f"saved/{reload}"] += 1
    total = len(seen)
    paired = joint["checked", "checked"]
    if total == 0 or sum(counts.values()) + paired != total:
        raise ValueError("Expected a complete nonempty installation inventory")
    return {
        "inputs": total,
        "both_checked": paired,
        "both_checked_percent": round(100 * paired / total, 2),
        "direct_checked_percent": round(100 * direct["checked"] / total, 2),
        "saved_checked_percent": round(100 * saved["checked"] / total, 2),
        "direct": dict(direct.most_common()),
        "saved": dict(saved.most_common()),
        "first_rejections": dict(counts.most_common()),
    }


def installation_changes(before, after):
    """Compare the same sources, independent of ordering and changes to the corpus."""
    def index(rows):
        installation_summary(rows)
        return {source: (direct, saved) for source, _, direct, saved in rows}

    previous, current = index(before), index(after)
    shared = sorted(previous.keys() & current.keys())
    changes = {"added": sorted(current.keys() - previous.keys()),
               "removed": sorted(previous.keys() - current.keys())}
    for i, name in enumerate(("direct", "saved")):
        changes[name] = {
            "gained": [s for s in shared if previous[s][i] != "checked" == current[s][i]],
            "lost": [s for s in shared if previous[s][i] == "checked" != current[s][i]],
        }
    return changes


def check_installations(lean, check_theorems, args):
    """Replay the closed corpus, respecting build failures and missing provisions."""
    from concurrent.futures import ThreadPoolExecutor

    if len(args) != 3:
        raise ValueError("Usage: --psi-installations OMEGA CORPUS_DIRECTORY NEW_DIRECTORY")
    omega, census, directory = (Path(path).resolve() for path in args)
    binary = Path(os.environ["PSISYNC_OMEGA_BIN"]).resolve(strict=True)
    directory.mkdir()
    # Check the theory once in a fresh directory. Reuse its executable
    # across the corpus when the Lean toolchain includes the C driver.
    prefix = Path(verify.run([lean, "--print-prefix"]).strip())
    compiled = (prefix / "bin" / "leanc").is_file()
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES,
                                    "PsiCompatibilityCheck", build=compiled) as (stage, env, entry):
        host_projection(lean, env, stage, omega)
        results = {}
        # A reporting-only binary must never produce a passing inventory.
        ordinary_reports(binary, entry, env, stage, omega)
        for corpus in ("application", "programs"):
            app = corpus == "application"
            root = omega / ("source" if app else "samples") / corpus
            expected = sorted(p.relative_to(omega).as_posix() for p in root.rglob("main.omg")
                              if not app or "tests" not in p.relative_to(root).parts)
            records = [json.loads(row) for row in (census / f"{corpus}.jsonl").read_text().splitlines()]
            if not expected or [row[0] for row in records] != expected:
                raise ValueError(f"Missing or unexpected {corpus} source paths")
            groups = list(classify_corpus(entry, env, stage, records))
            measured = []

            def run_one(row):
                name, status, report = row
                if status != "report":
                    return "no-report", "no-report"
                published = (census / "images" / name).with_suffix(".psi")
                return installed_sample(omega, binary, entry, env, stage, Path(name), report,
                                        published, 440 if app else 360)

            with (directory / f"{corpus}.tsv").open("x") as log, \
                    ThreadPoolExecutor(max_workers=1 if app else 2) as pool:
                print("source", "first", "direct", "saved", sep="\t", file=log)
                for group, (direct, saved) in zip(groups, pool.map(run_one, records), strict=True):
                    result = group["source"], group["first"], direct, saved
                    print(*result, sep="\t", file=log, flush=True)
                    measured.append(result)
            results[corpus] = installation_summary(measured)
            print(f"{corpus} direct and saved results: {results[corpus]}", flush=True)
            with (SOURCE / "PSISYNC-HOST-workloads.tsv").open() as ledger:
                prefix = root.relative_to(omega).as_posix() + "/"
                prior = [(row["source"], row["first_publication"], row["direct"], row["saved"])
                         for row in csv.DictReader(ledger, delimiter="\t")
                         if row["source"].startswith(prefix)]
            results[corpus]["since_baseline"] = installation_changes(prior, measured)
        (directory / "installations.json").write_text(json.dumps(results, indent=2) + "\n")


def check_reports(lean, check_theorems, args):
    """Replay complete projection lines from existing CLI reports without compiling guest code."""
    if not args:
        raise ValueError("Usage: --psi-reports REPORT ...")
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck") as (
            out, env, entry):
        manifests = []
        names = []
        for name in args:
            lines = [line for line in Path(name).read_text().splitlines() if line.startswith("psisync-")]
            if not lines:
                raise ValueError(f"No synchronization projection in {name}")
            manifests.extend(lines)
            names.extend([name] * len(lines))
        rows = out / "reports"
        rows.write_text("\n".join(manifests) + "\n")
        groups = verify.run([*entry, rows], cwd=SOURCE, env=env).splitlines()
        for name, group in zip(names, groups, strict=True):
            print(f"{name} {group}")


def replay_entry(lean, env, out):
    """Elaborate the replay checker once inside this verification's fresh Lean environment."""
    verify.run([lean, "-DwarningAsError=true", "-o", out / "PsiCompatibilityCheck.olean",
                "PsiCompatibilityCheck.lean"], cwd=SOURCE, env=env)
    runner = out / "Replay.lean"
    runner.write_text("import PsiCompatibilityCheck\n")
    return [lean, "-DwarningAsError=true", "--run", runner]


def compatibility(lean, env, out, omega):
    """Cross-check the independent summary and group source failures without granting authority."""
    entry = replay_entry(lean, env, out)
    path = out / "compatibility.tsv"
    clean = "psisync-v6.1 report rows=2 obligations=0 first_row=0 first_tag=0 map=0000"
    mixed = "psisync-v6.1 report rows=3 obligations=2 first_row=2 first_tag=71 map=0047ff"
    path.write_text(clean + "\n" + mixed + "\n")
    result = verify.run([*entry, path], cwd=SOURCE, env=env)
    if result.splitlines() != ["no-projected-effects", "obligation-71"]:
        raise RuntimeError(f"Unexpected compatibility results: {result}")
    for invalid in ("", clean[:-2], clean + "00", clean[:-1] + "x", clean[:-2] + "ff",
                    mixed.replace("first_tag=71", "first_tag=0"), mixed.replace("rows=3", "rows=2")):
        path.write_text(invalid + "\n")
        error = verify.run([*entry, path], cwd=SOURCE, env=env, expected=(1,))
        if "Incomplete or inconsistent report" not in error and "Empty compatibility input" not in error:
            raise RuntimeError(f"Unexpected compatibility failure: {error}")
    samples = list(classify_corpus(entry, env, out, [
        ("pure", "report", clean), ("mixed", "report", mixed),
        ("failure", "compile-error", "rejected"), ("unfinished", "inspect-timeout", ""),
    ]))
    register = json.loads((SOURCE / "PSISYNC-V6.json").read_text())
    write_coverage(out, {**register, "certified": {"test": []}}, {"test": samples})
    counts = json.loads((out / "coverage.json").read_text())["test"]
    if (counts["total"], counts["inspected"], counts["neutral_maps"],
            counts["registered_v6_sources"], samples[1]["tags"]) != (4, 2, 1, 0, [71, 255]):
        raise RuntimeError(f"Unexpected workload coverage: {counts}")
    inventory = (out / "workloads.tsv").read_text().splitlines()
    if inventory[1:] != [
            "failure\tcompile-error\tunavailable\tno",
            "mixed\tobligation-71\t71,255\tno",
            "pure\tno-projected-effects\tnone\tno",
            "unfinished\tinspect-timeout\tunavailable\tno"]:
        raise RuntimeError(f"Unexpected workload inventory: {inventory}")
    measured = installation_summary([
        ("pure", "no-projected-effects", "checked", "checked"),
        ("provider", "obligation-38", "checked", "missing-provider"),
        ("dormant", "obligation-38", "refused-71-255", "missing-provider"),
        ("build", "compile-error", "no-report", "no-report"),
    ])
    if (measured["both_checked_percent"] != 25 or measured["direct_checked_percent"] != 50 or
            measured["saved_checked_percent"] != 25 or measured["first_rejections"] != {
                "publication/compile-error": 1, "direct/refused-71-255": 1,
                "saved/missing-provider": 1}):
        raise RuntimeError(f"Unexpected installation attribution: {measured}")
    for diagnostic, result in (
        (b"target has no unique checked entry contract", "no-unique-entry"),
        (b"no trusted host implementation matches boundary", "no-host-implementation"),
        (b"has no provider on target", "missing-provider"),
        (b"Psi synchronization admission refused machine 1, tag 38, fact 252", "refused-38-252"),
        (b"calling policy execution: unreviewed synchronization in executable Psi",
         "refused-calling-policy"),
        (b"unknown", "unavailable"),
    ):
        if launch_failure(200, diagnostic) != result or launch_failure(1, diagnostic) != "launch-error-1":
            raise RuntimeError(f"Incorrect refusal attribution: {result}")
    delta = installation_changes([
        ("old", "compile-error", "no-report", "no-report"),
        ("a", "obligation-38", "checked", "missing-provider"),
        ("b", "obligation-38", "unavailable", "checked"),
    ], [
        ("b", "no-projected-effects", "checked", "checked"),
        ("a", "compile-error", "no-report", "no-report"),
        ("new", "no-projected-effects", "checked", "checked"),
    ])
    if delta != {"added": ["new"], "removed": ["old"],
                 "direct": {"gained": ["b"], "lost": ["a"]},
                 "saved": {"gained": [], "lost": []}}:
        raise RuntimeError(f"Unexpected installation changes: {delta}")
    dispatch_controls(entry, env, out)
    call_controls(entry, env, out)
    if omega is None:
        return
    entry = [*entry, "--v62"]
    host_projection(lean, env, out, omega)
    self_projection(lean, env, out, omega)
    native_input(lean, env, out, omega)
    request_admission(lean, env, out, omega)
    for corpus, certified in register["certified"].items():
        manifest = out / f"{corpus}.files"
        sources = manifest.read_text().splitlines()
        result = verify.run([lean, "-DwarningAsError=true", "--run",
                             "PsiCompatibilitySources.lean", manifest], cwd=SOURCE, env=env)
        groups = result.splitlines()
        accepted = [Path(name).relative_to(omega).as_posix()
                    for name, group in zip(sources, groups, strict=True) if group == "certified-v6"]
        if accepted != certified:
            raise RuntimeError(f"Diagnostic mismatch for {corpus}: {accepted}")
        print(f"V6.1 {corpus} source groups: {dict(Counter(groups).most_common())}", flush=True)

    if binary := os.environ.get("PSISYNC_OMEGA_BIN"):
        ordinary_reports(Path(binary).resolve(), entry, env, out, omega)
        typed_local_projection(Path(binary).resolve(), entry, env, out, omega)
        runner_projection(Path(binary).resolve(), entry, env, out, omega)
        numeric_projection(Path(binary).resolve(), entry, env, out, omega)
        timer_projection(Path(binary).resolve(), entry, env, out, omega)
        native_launch(Path(binary).resolve(), out, omega)
        request_products(Path(binary).resolve(), out, omega)
        self_host_comparisons(Path(binary).resolve(), out, omega)


def comparison_results(output, required):
    """Every planned case must finish through both ordinary engines."""
    key = r"`([^`]+)` in group `([^`]+)` \(target `linux_x86_64`\): "
    planned = re.findall("^test plan for " + key, output, re.MULTILINE)
    passed = re.findall("^test " + key + r"passed on Psi interpreter, native; native/Psi comparison agrees$",
                        output, re.MULTILINE)
    if (not required.issubset(name for name, _ in planned) or not planned or
            len(set(planned)) != len(planned) or Counter(planned) != Counter(passed)):
        raise RuntimeError(f"Incomplete self-host comparison: {planned!r}, {passed!r}")
    return len(passed)


def request_admission(lean, env, out, omega):
    path = omega / "source/application/ocreq/emit_psi.omg"
    check = [lean, "-DwarningAsError=true", "--run", "PsiRequestProductCheck.lean"]
    print(verify.run([*check, path], cwd=SOURCE, env=env).strip(), flush=True)
    source = path.read_text()
    changed = out / "altered-request.omg"
    for old, new in (("&& admitted(out, true, val)", "&& true"),
                     ("&& admitted(out, false, 0)", "|| admitted(out, false, 0)"),
                     ("dst.bytes[i] = src.bytes[i]", "dst.bytes[i] = 0"),
                     ("program.synchronization.obligations == 0", "true"),
                     ("program.op_count == 1", "program.op_count >= 1"),
                     ("program.op_imm[1] == value as u64", "true")):
        if source.count(old) != 1:
            raise ValueError(f"Review the OCREQ admission control: {old}")
        changed.write_text(source.replace(old, new))
        error = verify.run([*check, changed], cwd=SOURCE, env=env, expected=(1,))
        if "Unexpected OCREQ admission syntax" not in error:
            raise RuntimeError(f"Unexpected product admission failure: {error}")


def request_products(binary, out, omega):
    """Run the unmodified emitter and interpreter in a test-only package."""
    import shutil

    project = out / "request-products"
    package = project / "requests"
    # Keep interpreter tests and their provider set out of the application.
    for path in ("foundation/wire", "subsystems/compiler/foundation",
                 "subsystems/compiler/psi", "subsystems/interpreter"):
        shutil.copytree(omega / "source" / path, project / path)
    shutil.copytree(SOURCE / "ocreq", package)
    for unit in ("emit_psi.omg", "outcome.omg"):
        shutil.copyfile(omega / "source/application/ocreq" / unit, package / unit)
    output = verify.run([binary, "build", "--compare-tests", "--target", "linux_x86_64",
                         "--build-dir", project / "result", "build.omg"], cwd=package)
    count = comparison_results(output, {"request_byte", "request_unit", "refused_product"})
    print(f"OCREQ: {count} product admission comparisons agreed.", flush=True)


def self_host_comparisons(binary, out, omega):
    """Use the real test cohorts. Each selection has to pass its own entry check."""
    for directory, selection, required in (
        ("compiler/psi", [], {"sync-executable::compatibility_rows",
                              "sync-executable::target_separation",
                              "sync-executable::local_boolean_proposal"}),
        ("interpreter", ["--group", "PsiParityTests::run"], {
            "check_atomic_bound_overflow", "check_replay_argument_identity",
            "check_wire_atomic_event", "check_wire_requires_closed_verdict",
            "native_provider_borrow_geometry", "process_exit_preserves_prior_output",
            "console_byte_reads_preserve_budget_and_capability",
            "console_line_capacity_and_end_of_input", "record_slice_values",
            "saved_sync_effects"})):
        build = Path("source/subsystems") / directory / "build.omg"
        stage = out / f"compare-{build.parent.name}"
        output = verify.run([binary, "build", "--compare-tests", "--target", "linux_x86_64",
                             "--build-dir", stage, *selection, build], cwd=omega)
        count = comparison_results(output, required)
        print(f"{directory}: {count} ordinary Psi and native comparisons agreed.", flush=True)


def native_input(lean, env, out, omega):
    root = omega / "source-rust/subsystems"
    driver = "compiler/psi-to-native/driver"
    codec = "compiler/psi/artifact/codec"
    pending = {f"{driver}/driver.rs", f"{driver}/image/components/components.rs",
               f"{driver}/synchronization.rs", f"{codec}/synchronization.rs", f"{codec}/lib.rs",
               "interpreter/interpreter.rs", "interpreter/embedding/program/execution.rs",
               "interpreter/embedding/instance/component_binding.rs",
               "interpreter/embedding/instance/instance.rs"}
    for line in (SOURCE / "PSISYNC-NATIVE-INPUT.sha256").read_text().splitlines():
        digest, path = line.split()
        if path not in pending or digest != hashlib.sha256((root / path).read_bytes()).hexdigest():
            raise RuntimeError(f"Review the shared Rust admission boundary: {path}")
        pending.remove(path)
    if pending:
        raise RuntimeError(f"Missing shared Rust admission sources: {pending}")
    rule = root / codec / "synchronization.rs"
    check = [lean, "-DwarningAsError=true", "--run", "PsiNativeInputCheck.lean"]
    runtime = root / "interpreter/instructions/execution/atomic_operations.rs"
    print(verify.run([*check, rule, runtime], cwd=SOURCE, env=env).strip(), flush=True)
    source = rule.read_text()
    change = out / "native-rule.rs"
    for old, new in (("Other(0) => true", "Other(121) => true"),
                     ("Other(_) => false", "Other(_) => true"),
                     ("CatalogCall => true", "Other(111) => true"),
                     ("!descriptors.is_empty()", "true"),
                     ("ids.contains(&d.machine)", "true"),
                     ("row == CatalogCall && !*local", "false"),
                     ("Atomic(_) => true", "Atomic(_) => false"),
                     ("if event.ordering_is_legal()", "if true"),
                     ("AtomicAccess { .. } => 255", "AtomicAccess { .. } => 0"),
                     ("AtomicFence { .. } => 76", "AtomicFence { .. } => 0"),
                     ("CompareExchangeOnce { .. } => 74", "CompareExchangeOnce { .. } => 75"),
                     ("MayBlock => true", "Other(121) => true"),
                     ("BoundaryCall(_) => true", "Other(38) => true")):
        if source.count(old) != 1:
            raise RuntimeError(f"Unexpected native decision syntax for {old}")
        change.write_text(source.replace(old, new))
        result = verify.run([*check, change, runtime], cwd=SOURCE, env=env, expected=(1,))
        if "Rust native" not in result:
            raise RuntimeError(f"Unexpected native rule failure: {result}")

    guard = "Some(ScalarCell::Local(_))"
    body = runtime.read_text()
    if body.count(guard) != 1:
        raise RuntimeError("Unexpected atomic backing guard")
    change.write_text(body.replace(guard, "Some(_)"))
    result = verify.run([*check, rule, change], cwd=SOURCE, env=env, expected=(1,))
    if "interpreter access guard" not in result:
        raise RuntimeError(f"Unexpected guard failure: {result}")


def native_launch(binary, out, omega):
    """Exercise the source and saved product paths under the same native profile."""
    import subprocess

    for label, source in (("neutral", "build/program_launch_grant/valid"),
                          ("local", "language/atomic_param_swap_and_bool/positive"),
                          ("fence", "language/atomic_boolean_store")):
        main = omega / "samples/spec" / source / "main.omg"
        artifact = out / f"native-{label}.psi"
        base = [binary, "--target", "linux_x86_64"]
        issued = verify.run([*base, "--emit-psi", artifact, main], cwd=omega)
        [manifest] = re.findall(r"^Psi manifest ([a-f0-9]{64})$", issued, re.MULTILINE)
        for mode, inputs in (("source", [main]), ("saved", ["--trusted-artifact", manifest, artifact])):
            stage = out / f"native-{label}-{mode}"
            run = subprocess.run([*base, "--build-dir", stage, *inputs], cwd=omega,
                                 capture_output=True, stdin=subprocess.DEVNULL, timeout=120)
            published = (stage / "omega-program").is_file()
            if label in ("neutral", "local"):
                if run.returncode != 0 or not published:
                    raise RuntimeError(f"Native {mode} {label} compilation failed: {run.stderr[:512]!r}")
            elif (run.returncode != 1 or published or not re.search(
                    rb"native synchronization admission refused machine [1-9][0-9]*, tag 76\b",
                    run.stderr)):
                raise RuntimeError(f"Missing {mode} native refusal: {run.stderr[:512]!r}")
    print("Ordinary native source and saved builds accepted neutral and local code and refused fences.", flush=True)


def atomic_policy(lean, env, out, paths, *, mandatory=False, hosted=False, typed=False):
    check = [lean, "-DwarningAsError=true", "--run", "PsiAtomicPolicyCheck.lean"]
    if hosted:
        if not mandatory or len(paths) != 8:
            raise ValueError("Incomplete hosted atomic policy inputs")
        check.append("--typed-cli" if typed else "--hosted-cli")
    elif mandatory:
        check.append("--mandatory")
    boundary = (
        (3, "return !reentrant;", "return true;"),
        (3, "_ if reentrant => false", "_ if reentrant => true"),
        (3, "StaticInterruptArrivalFrame => interrupts", "StaticInterruptArrivalFrame => true"),
        (3, "local_provider_choice(module, id, admission, interrupts)", "true"),
        (3, "reviewed, |_| false, false)", "reviewed, |_| true, false)"),
        (3, "reviewed, |_| false, false)", "reviewed, |_| false, true)"),
        (3, "first_unreviewed_hardware_row(module, root, Admission::Native)", "None"),
        (3, "first_unreviewed_hardware_row(module, root, Admission::Publication)", "None"),
        (3, "|| has_registrar(module) {", "{"),
        (3, "Other(152 | 153) if interrupts => true", "Other(152 | 153) => true"),
        (3, "if module.machine(candidate.candidate).is_none()", "if false"),
        (3, "reviewed_boundary(module, id, false)", "true"),
        (6, "|| !helpers_match(module)", "|| false"),
        (6, "|| cb.static_machine_ordinal as usize != ordinal", "|| false"),
        (6, "if entries.next().is_some()", "if false"),
        (7, "terminal_codec::first_unreviewed_row(self.module(), root)",
         "terminal_codec::first_unreviewed_publication_row(self.module(), root)"),
        (7, "closed.admits_package_policy(entry)", "true"),
    ) if hosted else (
        (3, "if !decl.published_synchronous_entries.is_empty() {", "if false {"),
        (3, "StaticInterruptArrivalFrame => false", "StaticInterruptArrivalFrame => true"),
        (3, "local_provider_choice(module, id)", "true"),
        (3, "reviewed, |_| false)", "reviewed, |_| true)"),
        (3, "reviewed_for_publication, |_| false)", "reviewed_for_publication, |_| true)"),
    )
    screen = (
        (3, "if !accepted {", "if false {"),
        (3, "first_unreviewed_with(module, root, reviewed,",
         "first_unreviewed_with(module, root, reviewed_for_publication,"),
        (3, "&& *caller)", "|| *caller)"),
        *boundary,
        (3, "requirements.peek().is_some()", "true"),
        (3, "plans.len() != sites.len()", "false"),
        (3, "|| covered[index]", "|| false"),
        (3, "|| plans[index].target != site.target", "|| false"),
        (3, "covered.into_iter().all(|present| present)", "true"),
        (3, "caller || direct_caller_transfers(module)", "true"),
        (3, "Other(141 | 142)", "Other(141 | 142 | 255)"),
    ) if mandatory else ((3, "170..=176 | 255", "170..=175 | 255"),)
    print(verify.run([*check, *paths], cwd=SOURCE, env=env).strip(), flush=True)
    for index, old, new in (
        (0, "Self::Publish => matches!(self, Self::NoOrdering),",
         "Self::Publish => matches!(self, Self::NoOrdering | Self::Receive),"),
        (1, "2 => Receive, 3 => Publish,", "2 => Publish, 3 => Receive,"),
        (2, "3u8 -> failure == 1u8,", "3u8 -> failure == 1u8 || failure == 2u8,"),
        (2, "ord.value == 3u8 || ord.value == 5u8", "ord.value == 2u8 || ord.value == 5u8"),
        (2, "sync_cmpxchg_orderings_legal(succ.value, fail.value)", "true"),
        *screen,
        *(((3, "SynchronizationRow::Other(0 | 125 | 126)", "SynchronizationRow::Other(0 | 125 | 126 | 152)"),
           (3, "matches!(row, Other(125 | 126)) && *transfer", "matches!(row, Other(125 | 126))"),
           (3, "&& !*transfer", "&& false")) if typed else ()),
        (3, "AtomicAccess { .. } => 255", "AtomicAccess { .. } => 0"),
        (4, "if !guest_atomic {", "if false {"),
        (5, "parent.access.atomic == Some(atom)", "parent.access.atomic.is_some()"),
        (5, "atom.scalar_type() == scalar_type", "true"),
    ):
        text = paths[index].read_text()
        if old not in text:
            raise ValueError(f"Missing atomic order control: {old}")
        altered = out / "changed-orders"
        altered.write_text(text.replace(old, new, 1))
        sources = list(paths)
        sources[index] = altered
        message = verify.run([*check, *sources], cwd=SOURCE, env=env, expected=(1,))
        if "atomic order" not in message:
            raise RuntimeError(f"Unexpected order rejection: {message}")


def split_workloads(omega, entry, env, stage, directory):
    """Keep publication, direct invocation and bare reload results separate."""
    binary = Path(os.environ["PSISYNC_OMEGA_BIN"]).resolve(strict=True)
    directory.mkdir()
    root = omega / "source/application"
    apps = sorted(p for p in root.rglob("main.omg") if "tests" not in p.relative_to(root).parts)
    if not apps:
        raise ValueError("Missing application corpus")
    fence = omega / "samples/spec/language/atomic_boolean_store/main.omg"
    sample = omega / "samples/programs/algorithms/bubble_sort/main.omg"
    measured = []
    with (directory / "split.tsv").open("x") as log:
        print("source", "first_publication", "direct", "saved", sep="\t", file=log)
        for path in [fence, sample, *apps]:
            name = path.relative_to(omega).as_posix()
            status, report = publish_sample(omega, binary, binary, path, directory, 440)
            [group] = classify_corpus(entry, env, stage, [(name, status, report)])
            direct = saved = "no-report"
            if status == "report":
                published = (directory / "images" / name).with_suffix(".psi")
                direct, saved = installed_sample(omega, binary, entry, env, stage, Path(name),
                                                 report, published, 440, split=True)
            row = name, group["first"], direct, saved
            print(*row, sep="\t", file=log, flush=True)
            print(*row, flush=True)
            if path == fence and row[1:] != ("obligation-76", "uncertified", "uncertified"):
                raise RuntimeError(f"Review ordinary fence fallback: {row}")
            if path == sample and direct != "checked":
                raise RuntimeError(f"Missing positive hosted control: {row}")
            if path in apps:
                measured.append(row)
    print(json.dumps(installation_summary(measured), indent=2))


def check_host_review(lean, check_theorems, args):
    """Review the split-mode host without certifying the ordinary fallback."""
    if len(args) not in (1, 2):
        raise ValueError("Usage: --psi-host-review OMEGA [NEW_WORKLOAD_DIRECTORY]")
    check_boundary()
    omega = Path(args[0]).resolve(strict=True)
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck") as (
            out, env, entry):
        host_projection(lean, env, out, omega, split=True)
        dispatch_controls(entry, env, out)
        print("Reviewed split-mode host and exact replay. Ordinary fallback remains uncertified.")
        if len(args) == 2:
            split_workloads(omega, [*entry, "--v62"], env, out, Path(args[1]).resolve())


def service_controls(omega, binary, entry, env, stage):
    """Check two real Linux Builds without installing a receiving host lock."""
    import sys

    example = SOURCE / "examples/construction-host"
    library = stage / "console-library"
    verify.run([sys.executable, "-B", example / "stage_library.py", omega / "source/library", library],
               cwd=SOURCE, env=env)
    for profile, sample in (("console", "basics/cli_mvp"), ("output", "algorithms/topological_order")):
        service_fixture(omega, binary, entry, env, stage / profile, library, profile, sample)


def inactive_targets(entry, env, out, main, published):
    # The two labels have equal wire lengths. Swap them without changing
    # any other byte. Local uniqueness, Linux and its candidate all survive.
    image = published.read_bytes()
    first, second = b"linux_arm64", b"macos_arm64"
    if image.count(first) != 1 or image.count(second) != 1:
        raise RuntimeError("Review the inactive exit target locations")
    left, right = image.index(first), image.index(second)
    if left >= right:
        raise RuntimeError("Review the inactive exit target order")
    wrong = out / "reordered.psi"
    wrong.write_bytes(image[:left] + second + image[left+len(first):right] +
                      first + image[right+len(second):])
    reason = verify.run([*entry, "--service-translation", main.with_name("build.omg"),
                         (out / "published.entry").read_text().strip(), wrong, out / "published.control"],
                        cwd=SOURCE, env=env, expected=(1,))
    if "wrong executable provider roster" not in reason:
        raise RuntimeError(f"Unexpected inactive target refusal: {reason}")
    print("Refused reordered inactive exit targets with unchanged Linux provider.", flush=True)


def service_fixture(omega, binary, entry, env, work, library, profile, sample):
    import subprocess

    work.mkdir()
    scratch = work / "direct"
    scratch.mkdir()
    local = {**env, "OMEGA_LIBRARY_ROOT": str(library),
             **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
    for key in ("OMEGA_HOST_PACKAGE_LOCK", "OMEGA_HOST_PACKAGE_LOCK_BLAKE3"):
        local.pop(key, None)
    main = omega / "samples/programs" / sample / "main.omg"
    build = main.with_name("build.omg")
    before = source_snapshot(main.parent)
    # This test uses the temporary SDK only for this child. Keep the
    # ordinary environment and the receiving host's authority untouched.
    issued = work / "published.psi"
    target = ["--target", "linux_x86_64"]
    verify.run([binary, "build", *target, "--emit-psi", issued, build.relative_to(omega)],
               cwd=omega, env=local)
    scan = verify.run([binary, "psi", "inspect", "--artifact", issued], cwd=omega, env=local)
    rows, control = work / "rows", work / "control"
    rows.write_text(projection(scan))
    control.write_text(control_projection(scan.splitlines()))
    root = machine_entry(scan)
    compare_services(entry, env, build, profile, issued, root, control)
    direct = subprocess.run([binary, "run", "--keep", *target, "--psi-work-budget", "1",
                             build.relative_to(omega)], cwd=omega, env=local, timeout=240,
                            capture_output=True, stdin=subprocess.DEVNULL)
    if direct.returncode != 200 or b"Work budget exhausted" not in direct.stderr:
        raise RuntimeError(f"Missing console installation: {direct.stderr[:512]!r}")
    [dispatch] = scratch.glob("*/psi.dispatch")
    retained = dispatch.with_name("program.oterm")
    if source_snapshot(main.parent) != before or retained.read_bytes() != issued.read_bytes():
        raise RuntimeError("The console source or publication changed")
    args = ["--control", control, dispatch.with_name("psi.vm"), rows, dispatch, root, issued, retained]
    checked = [*entry, "--service-build", build, *args]
    result = verify.run(checked, cwd=SOURCE, env=env).strip()
    if f" {PUBLICATION_CHECKS} " not in result:
        raise RuntimeError("Missing console publication identity")
    if not result.endswith(" service-build=checked exit-bytes=checked control=checked"):
        raise RuntimeError(f"Missing console check: {result}")

    def refuse(cmd):
        reason = verify.run(cmd, cwd=SOURCE, env=env, expected=(1,))
        if "Unsupported or mismatched dispatch" not in reason:
            raise RuntimeError(f"Unexpected service refusal: {reason}")

    refuse([*entry, *args])
    other = omega / "samples/programs/algorithms/dijkstra_binary_heap/build.omg"
    refuse([other if a == build else a for a in checked])
    if profile == "output":
        # All graph inputs remain consistent. The two dispatch tables
        # agree with one another even after granting the dormant host read.
        original = dispatch.read_text()
        if original.count("10:0:253:0") != 1 or original.count("26fd00007901") != 1:
            raise RuntimeError("Review the unbound descriptor read")
        grant = work / "granted"
        grant.write_text(original.replace("10:0:253:0", "10:0:4:0").replace("26fd00007901", "260400007901"))
        verify.run([entry[0], "-DwarningAsError=true", "PsiOutputExamples.lean"], cwd=SOURCE,
                   env={**env, "PSISYNC_OUTPUT_TEST": str(work), "PSISYNC_OUTPUT_VM": str(dispatch.with_name("psi.vm"))})
        refuse([*(grant if a == dispatch else a for a in checked), grant, retained])
        console = omega / "samples/programs/basics/cli_mvp/build.omg"
        refuse([console if a == build else a for a in checked])
        print(f"Checked shared array references and refused a coordinated input grant. {result}", flush=True)
        qualification_controls(omega, binary, entry, local, work)
        return

    # Preserve equality of the publication and every installed byte, the
    # unchanged reports and the VM. Each changed field must matter by itself.
    image = issued.read_bytes()
    wrong = work / "replacement.psi"
    forged = [wrong if arg in (issued, retained) else arg for arg in checked]

    # Locate the exit candidate in the executable section, independently
    # of the scope and dispatch. Only this negative test uses the offset.
    controls = verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiSiteWireCheck.lean",
                           "--providers", issued], cwd=SOURCE, env=env).strip()
    position, summary = controls.splitlines()
    match = re.fullmatch(r"exit candidate offset=([0-9]+)", position)
    if not match or "Refused 23 provider changes" not in summary:
        raise RuntimeError(f"Unexpected provider controls: {controls}")
    offset = int(match[1])
    if image[offset:offset+8] != (9).to_bytes(8, "little"):
        raise RuntimeError("Review the console exit candidate")
    wrong.write_bytes(image[:offset] + bytes([8]) + image[offset+1:])
    reason = verify.run([*entry, "--service-translation", build, root, wrong, control],
                        cwd=SOURCE, env=env, expected=(1,))
    if "wrong executable provider roster" not in reason:
        raise RuntimeError(f"Unexpected provider refusal: {reason}")
    refuse(forged)
    print(summary, "Refused a redirected exit in every installed copy.", flush=True)

    def wrong_owner(project, publication):
        preflight = [*entry, "--service-translation", project, root, publication, control]
        reason = verify.run(preflight, cwd=SOURCE, env=env, expected=(1,))
        if "wrong project owner" not in reason:
            raise RuntimeError(f"Unexpected project identity refusal: {reason}")

    # These real Builds select the same entry and services. Leave all
    # executable and provider evidence unchanged and switch just the Build.
    construction = construction_main(omega).with_name("build.omg")
    wrong_owner(construction, issued)
    refuse([construction if a == build else a for a in checked])
    # Replace all binary and textual copies of the entry package together.
    # Agreement between the image's own copies cannot supply the source key.
    matches = set(re.findall(rb"package:([0-9a-f]{64})::declaration\(path\(main\.omg::entry_start\)", image))
    if len(matches) != 1:
        raise RuntimeError("Expected one semantic entry package")
    key = matches.pop()
    raw = bytes.fromhex(key.decode())
    changed = bytes([raw[0] ^ 1]) + raw[1:]
    if raw not in image:
        raise RuntimeError("Missing binary entry owner")
    wrong.write_bytes(image.replace(key, changed.hex().encode()).replace(raw, changed))
    wrong_owner(build, wrong)
    refuse(forged)
    print("Refused Construction against CLI MVP and a coordinated entry package change.", flush=True)
    mutations = 0
    for needle, copies in (
        (b"LinuxX86Console::write_line", 7),
        (b"NativeProcessExit::exit_process", 7),
        (bytes.fromhex("4eefdb41805c2afdb359161619bb0fe0d00eb470a60fbd946a7bc5e423979532"), 2),
        (bytes.fromhex("536e550ca6d90ccc3e696750b67370d6d32f74eaa914d4263d4b08d1d01088cf"), 7),

    ):
        positions = [m.start() for m in re.finditer(re.escape(needle), image)]
        if len(positions) != copies:
            raise RuntimeError(f"Review service identity multiplicity {len(positions)} for {needle!r}")
        for pos in positions:
            wrong.write_bytes(image[:pos] + bytes([image[pos] ^ 1]) + image[pos+1:])
            refuse(forged)
            mutations += 1
    # The first copy is the semantic provider declaration. The body's
    # repeated commitment is beyond the prefix and still checked by Rust.
    pos = image.index(bytes.fromhex("373fa9044db2c685a72640a9cb77eb2b6c4d01cfb420a6f27dbf9924298883c8"))
    wrong.write_bytes(image[:pos] + bytes([image[pos] ^ 1]) + image[pos+1:])
    refuse(forged)
    mutations += 1
    original = rows.read_text()
    if " offers=1:2,2:3," not in original:
        raise RuntimeError("Expected console offers")
    # Keep the selected call target. Change only the dormant offer.
    rows.write_text(original.replace(" offers=1:2,2:3,", " offers=1:2,2:2,"))
    try:
        refuse(checked)
    finally:
        rows.write_text(original)
    print(f"Refused missing and mismatched Builds, {mutations} coordinated image changes and a dormant offer. {result}",
          flush=True)


def qualification_controls(omega, binary, entry, env, work):
    """Hold both singleton domains and the emitted control to the LED fixture."""
    build = omega / "samples/programs/arithmetic/led_mixer/build.omg"
    issued, control = work / "led.psi", work / "led.control"
    verify.run([binary, "build", "--target", "linux_x86_64", "--emit-psi", issued,
                build.relative_to(omega)], cwd=omega, env=env)
    scan = verify.run([binary, "psi", "inspect", "--artifact", issued], cwd=omega, env=env)
    control.write_text(control_projection(scan.splitlines()))
    root = machine_entry(scan)
    compare_services(entry, env, build, "output", issued, root, control)
    # Locate the two-domain catalog independently, without assuming its
    # position or identity-table indices. Change one field per replay.
    from struct import pack

    image = issued.read_bytes()
    marker = pack("<IQQBI", 2, 1, 4, 1, 0)
    if image.count(marker) != 1:
        raise RuntimeError("Review the LED scalar catalog")
    start = image.index(marker)
    changed = work / "led-changed.psi"
    for offset, value in ((4, 0), (12, 5), (30, 1), (31, 32), (33, 1),
                          (36, 1), (44, 4), (109, 3), (121, 0)):
        if image[start+offset] == value:
            raise RuntimeError(f"Ineffective scalar qualification control at {offset}")
        changed.write_bytes(image[:start+offset] + bytes([value]) + image[start+offset+1:])
        result = verify.run([*entry, "--service-translation", build, root, changed, control],
                            cwd=SOURCE, env=env, expected=(1,))
        if "Service selection and publication disagree" not in result:
            raise RuntimeError(f"Unexpected scalar qualification rejection: {result}")
    print("Refused altered scalar domains, carrier types and completion records.", flush=True)


def mandatory_controls(omega, binary, entry, env, stage):
    """Exercise product entry paths. Only the bytes from this build may earn paired credit."""
    import subprocess

    def run(name, *args):
        folder = stage / name
        folder.mkdir()
        output = subprocess.run([binary, *args], cwd=omega, stdin=subprocess.DEVNULL, timeout=240,
                                env={**env, **dict.fromkeys(("TMP", "TEMP", "TMPDIR"), str(folder))},
                                capture_output=True)
        return folder, output

    target = ["--target", "linux_x86_64"]
    fence = Path("samples/spec/language/atomic_boolean_store/main.omg")
    refused = stage / "refused.psi"
    for mode, args, expected in (
        ("publication", ["--emit-psi", refused], 1),
        ("source", ["run"], 200),
        ("retained", ["run", "--keep"], 200),
    ):
        folder, output = run(mode, *args, *target, fence)
        if (output.returncode != expected or refused.exists() or
                not re.search(rb"Psi synchronization admission refused machine [0-9]+, tag 76\b", output.stderr)
                or any(folder.glob("*/program.oterm")) or any(folder.glob("*/psi.dispatch"))):
            raise RuntimeError(f"Expected fence refusal before {mode}: {output.stderr[:512]!r}")

    def paired(source, label, expected):
        published = stage / f"{label}.psi"
        mode = ["build"] if source.name == "build.omg" else []
        _, build = run(f"{label}-emit", *mode, "--emit-psi", published, *target, source)
        build.check_returncode()
        _, inspect = run(f"{label}-inspect", "psi", "inspect", "--artifact", published)
        inspect.check_returncode()
        report = inspect.stdout.decode()
        rows = stage / f"{label}.rows"
        rows.write_text(projection(report) + "\n")
        control = stage / f"{label}.control"
        control.write_text(control_projection(report.splitlines()))
        manifest = stage / f"{label}.vm"
        replay = [*entry, "--control", control, manifest, rows]
        captures = []
        for name, path in (("direct", source), ("reload", published)):
            folder, result = run(f"{label}-{name}", "run", "--keep", *target, path)
            if result.returncode != expected:
                raise RuntimeError(f"Unexpected {label} {name} result {result.returncode}: {result.stderr[:512]!r}")
            [dispatch] = folder.glob("*/psi.dispatch")
            [image] = folder.glob("*/program.oterm")
            if image.parent != dispatch.parent:
                raise RuntimeError(f"Unpaired {name} installation")
            captures.append(dispatch)
            replay.append(dispatch)
            lowered = dispatch.with_name("psi.vm").read_bytes()
            if name == "direct":
                manifest.write_bytes(lowered)
                replay.extend([machine_entry(report), published])
            elif manifest.read_bytes() != lowered:
                raise RuntimeError("Saved image changed the VM translation")
            replay.append(image)
        outcome = verify.run(replay, cwd=SOURCE, env=env).strip()
        if not outcome.startswith("serial-pair rows=") or not outcome.endswith(" control=checked"):
            raise RuntimeError(f"Missing paired installation or control check: {outcome}")
        if f" {PUBLICATION_CHECKS} " not in outcome:
            raise RuntimeError(f"Missing paired publication identities: {outcome}")
        print(f"{label} {outcome}", flush=True)
        return replay, rows, control, manifest, captures, published, outcome

    source = Path("samples/spec/build/program_launch_grant/valid/main.omg")
    replay, issued_rows, control, manifest, retained, issued, outcome = paired(source, "issued", 0)
    identity_controls(replay, env, retained)
    roster_controls(stage, replay, env, issued_rows, control, manifest, retained)
    print(verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiSiteWireCheck.lean", issued],
                     cwd=SOURCE, env=env).strip(), flush=True)
    if not outcome.endswith(" boundary-table=empty control=checked"):
        raise RuntimeError(f"Missing explicit zero table: {outcome}")
    proof = verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiExitBytesCheck.lean",
                        "--empty", issued], cwd=SOURCE, env=env).strip()
    zero = re.fullmatch(r"empty-entry=1 count-offset=([0-9]+) rejected=32", proof)
    if not zero:
        raise RuntimeError(f"Unexpected empty table check: {proof}")
    count = int(zero[1])
    neutral = issued.read_bytes()
    if neutral[count:count+4] != bytes(4):
        raise RuntimeError("Missing physical zero count")
    images = {issued, *(p.with_name("program.oterm") for p in retained)}
    if len(images) != 3 or not images.issubset(replay):
        raise RuntimeError("Missing independent no-boundary images")
    replacement = stage / "changed-empty.psi"
    neutral_replay = [replacement if a in images else a for a in replay]

    def reject_as_empty(data):
        replacement.write_bytes(data)
        reason = verify.run(neutral_replay, cwd=SOURCE, env=env, expected=(1,))
        if "Unsupported or mismatched dispatch" not in reason:
            raise RuntimeError(f"Unexpected empty table refusal: {reason}")

    # For this fixture the 35-byte envelope precedes the eight-byte
    # semantic magic, two u16 versions and two entry tags.
    if neutral[26] or neutral[49:57] != (1).to_bytes(8, "little"):
        raise RuntimeError("Unexpected regression entry layout")
    for damaged in (b"unreadable", neutral[1:], b"!" + neutral[1:],
                    neutral[:49] + bytes([2]) + neutral[50:],
                    neutral[:count] + bytes([1]) + neutral[count+1:],
                    neutral[:count] + bytes([2]) + neutral[count+1:],
                    neutral[:count+3] + bytes([128]) + neutral[count+4:]):
        reject_as_empty(damaged)
    print(f"Refused seven coordinated image replacements. {proof}", flush=True)
    # Preserve all bytes and provider rows. Only the independent code
    # evidence changes, so success cannot come from the old tag check.
    original = manifest.read_text()
    code = control.read_text()
    for path, changed in (
        (manifest, ""),
        (manifest, original + ";1:1/g"),
        (manifest, original.replace("/", "/c:18446744073709551615,", 1)),
        (control, code.replace(",", ",?,", 1)),
        (control, code.replace(",", ",l,", 1)),
    ):
        path.write_text(changed)
        try:
            verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
        finally:
            path.write_text(original if path == manifest else code)
    print(f"Refused unsupported source and five control substitutions. {outcome}")

    # The ordinary bundled provider forwards the public operation to a
    # distinct sealed primitive. They share the same public requirement.
    package = stage / "exit-program"
    package.mkdir()
    build = package / "build.omg"
    build.write_text("""use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "exit_identity" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
}
""")
    (package / "main.omg").write_text("""use {omega}/language/core/process/process_exit.omg;
machine entry_start() terminates? reaches |process_exit|::ProcessExit {
    |process_exit|::ProcessExit::exit_process(42 as i32);
}
""")
    replay, rows, exit_control, _, captures, published, outcome = paired(build, "exit", 42)
    compare_services(entry, env, build, "exit", published, "1", exit_control)
    reject_as_empty(published.read_bytes())
    print("Refused matching neutral reports over a real exit image.", flush=True)
    record = re.search(r" exits=([1-9][0-9]*):\1,([1-9][0-9]*):\1 ", rows.read_text())
    if not record or record[1] == record[2]:
        raise RuntimeError("Missing the two public and primitive exit sites")
    public, primitive = record.groups()
    if not outcome.endswith(" exit-bytes=checked control=checked"):
        raise RuntimeError(f"Missing byte-backed public requirement: {outcome}")
    proof = verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiExitBytesCheck.lean",
                        published, public, primitive], cwd=SOURCE, env=env).strip()
    found = re.fullmatch(r"requirement-offset=([0-9]+) boundary-offset=([0-9]+) rejected=75", proof)
    if not found:
        raise RuntimeError(f"Unexpected declaration check: {proof}")
    # Change the executable in all three places. Equality of the byte
    # strings, claims and VM translations must no longer suffice.
    offset, count = map(int, found.groups())
    image = published.read_bytes()
    if image[count:count+4] != (2).to_bytes(4, "little"):
        raise RuntimeError("Expected a pair of boundary declarations")
    reject_as_empty(image[:count] + bytes(8) + image[count+8:])
    print("Refused a cleared table count with surviving scope references.", flush=True)
    if image[offset:offset+8] != int(public).to_bytes(8, "little"):
        raise RuntimeError("Expected the public requirement in the executable")
    altered = image[:offset] + int(primitive).to_bytes(8, "little") + image[offset+8:]
    wrong = stage / "substituted.psi"
    wrong.write_bytes(altered)
    folder, refused = run("exit-substitution", "run", "--keep", *target, wrong)
    if (refused.returncode != 200 or b"hosted primitive differs" not in refused.stderr
            or any(folder.glob("*/program.oterm")) or any(folder.glob("*/psi.dispatch"))):
        raise RuntimeError(f"Expected refusal before installation: {refused.stderr[:512]!r}")
    images = {published, *(path.with_name("program.oterm") for path in captures)}
    if len(images) != 3 or not images.issubset(replay):
        raise RuntimeError("Missing independent exit images")
    name_report = verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiEntryNamesCheck.lean",
                              published, "entry_start"], cwd=SOURCE, env=env).strip()
    name = re.fullmatch(r"machines=[1-9][0-9]* entry=entry_start name-offset=([0-9]+) rejected=83 renamed=observed",
                        name_report)
    if not name:
        raise RuntimeError(f"Unexpected publication check: {name_report}")
    service = [*entry, "--service-build", build, *replay[len(entry):]]
    result = verify.run(service, cwd=SOURCE, env=env).strip()
    if not result.endswith(" service-build=checked exit-bytes=checked control=checked"):
        raise RuntimeError(f"Missing mandatory exit service replay: {result}")
    renamed = stage / "renamed.psi"
    pos = int(name[1])
    renamed.write_bytes(image[:pos] + b"X" + image[pos+1:])
    def refuse_service(cmd):
        refusal = verify.run(cmd, cwd=SOURCE, env=env, expected=(1,))
        if "Unsupported or mismatched dispatch" not in refusal:
            raise RuntimeError(f"Unexpected service refusal: {refusal}")

    refuse_service([renamed if a in images else a for a in service])
    # An SDK inventory change can affect both fields without changing a
    # provider's path or public method. Replace every copy consistently
    # and require the service reader to identify the precise disagreement.
    owner = b"0b219315122692284eff6e657a11ca62c349fa7a95ff6fa531640c188010cdda"
    previous = b"95a95a477d56c5b94a578e2fc917b2e45c2976f103db63a219a2103c784bdcfb"
    contract = bytes.fromhex("7d9cbb5837df8fd00fb0e7f291f29b79a18f443af61ee87c34a56b1ae4d0563a")
    prior_contract = bytes.fromhex("836cb7116e0457d7a40259e0ea0865d3aea97c9b1562806490edb802866ef8fd")
    if owner not in image or bytes.fromhex(owner.decode()) not in image or contract not in image:
        raise RuntimeError("Missing reviewed process exit owner or method contract")
    moved = image.replace(owner, previous).replace(bytes.fromhex(owner.decode()), bytes.fromhex(previous.decode()))
    replaced = image.replace(contract, prior_contract)
    stale = stage / "stale-provider.psi"
    for altered, expected in ((moved, "package"), (replaced, "contract"),
                              (moved.replace(contract, prior_contract), "package")):
        stale.write_bytes(altered)
        preflight = [*entry, "--service-translation", build, "1", stale, exit_control]
        reason = verify.run(preflight, cwd=SOURCE, env=env, expected=(1,))
        if f"wrong provider {expected}" not in reason:
            raise RuntimeError(f"Unexpected exit provider refusal: {reason}")
        refuse_service([stale if a in images else a for a in service])
    print("Refused stale exit provider package, contract and combined substitution.", flush=True)
    # Vary the directory, product and entry independently. Only edit the
    # temporary exit-program fixture and restore it before the next check.
    original = build.read_bytes()
    relocated = stage / "relocated" / "build.omg"
    relocated.parent.mkdir()
    relocated.write_bytes(original)
    refuse_service([relocated if a == build else a for a in service])
    try:
        for before, after in ((b"entry_start", b"main"), (b"exit_identity", b"exit_distinct")):
            if original.count(before) != 1:
                raise RuntimeError("Review the temporary service Build")
            build.write_bytes(original.replace(before, after))
            refuse_service(service)
    finally:
        build.write_bytes(original)
    if verify.run(service, cwd=SOURCE, env=env).strip() != result:
        raise RuntimeError("Restored service Build changed the pair")
    print(f"Refused two entry substitutions, a moved Build and a changed product. {name_report}", flush=True)
    forged = [wrong if arg in images else arg for arg in replay]
    reason = verify.run(forged, cwd=SOURCE, env=env, expected=(1,))
    if "Unsupported or mismatched dispatch" not in reason:
        raise RuntimeError(f"Unexpected byte substitution refusal: {reason}")

    links = record[0].rstrip()
    for path in [rows, *captures]:
        text = path.read_text()
        if text.count(links) != 1:
            raise RuntimeError("Exit sites changed on installation")
        if path != rows and (f"{primitive}:1:5:0" not in text or f"{public}:1:3:" not in text):
            raise RuntimeError("Expected a checked provider and an isolated completion")
        try:
            for changed in ("", f" exits={public}:{public}",
                            f" exits={primitive}:{public},{public}:{public}",
                            f" exits={public}:{public},{primitive}:{primitive}"):
                path.write_text(text.replace(links, changed))
                reason = verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
                if "Unsupported or mismatched dispatch" not in reason:
                    raise RuntimeError(f"Unexpected exit link refusal: {reason}")
        finally:
            path.write_text(text)
    # Remove all three records, then substitute one consistent but
    # incorrect requirement in all three. The effect rows are identical.
    originals = {path: path.read_text() for path in [rows, *captures]}
    try:
        for changed in ("", f" exits={public}:{public},{primitive}:{primitive}"):
            for path, text in originals.items():
                path.write_text(text.replace(links, changed))
            reason = verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
            if "Unsupported or mismatched dispatch" not in reason:
                raise RuntimeError(f"Unexpected coordinated substitution refusal: {reason}")
    finally:
        for path, text in originals.items():
            path.write_text(text)
    calls = stage / "calls"
    replay_calls, *_ = paired(calls / "build.omg", "installed-calls", 0)
    installed = [*entry, "--call-source", calls, *replay_calls[len(entry):]]
    receipt = verify.run(installed, cwd=SOURCE, env=env).strip()
    if not receipt.endswith(" boundary-table=empty source=checked control=checked"):
        raise RuntimeError(f"Missing installed source agreement: {receipt}")
    call_mutations(calls, installed, "Unsupported or mismatched dispatch", env)
    print("Rechecked all source substitutions on a real direct and saved pair.", flush=True)
    print(f"Process exit 42 on both paths. Refused 14 link changes and a replaced executable. "
          f"{proof} {outcome}", flush=True)


def wasm_image_controls(lean, env, out, omega):
    # The Omega driver test compares its entire output to this vector.
    # Lean independently constructs the source and validates the bytes.
    driver = omega / "source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native"
    source = (driver / "saved_psi_to_native_test.omg").read_text()
    test = source.partition("public machine test_freestanding_closed_module(")[2].partition("\n}")[0]
    match = re.search(r"let expected:\s*\[u8;\s*48\]\s*=\s*\[([^]]+)\];", test)
    if (not match or "build_constant_add_psiart_v4(buffers, 19u64, 23u64, true)" not in test
            or "bytes_eq(@buffers.image_output[..48u64], @expected[..])" not in test):
        raise RuntimeError("Missing freestanding Wasm driver comparison")
    image = bytes(int(x) for x in re.findall(r"(\d+)u8", match[1]))
    if len(image) != 48:
        raise RuntimeError("Unexpected freestanding Wasm image length")
    original = out / "freestanding.wasm"
    original.write_bytes(image)
    mutations = []
    for bit in range(len(image) * 8):
        changed = bytearray(image)
        changed[bit // 8] ^= 1 << (bit % 8)
        path = out / f"mutated-{bit}.wasm"
        path.write_bytes(changed)
        mutations.append(path)
    command = [lean, "-DwarningAsError=true", "--run", "PsiWasmBytesCheck.lean"]
    report = verify.run([*command, original, *mutations], cwd=SOURCE, env=env).strip()
    if report != "saved-wasm32 entry=1 bytes=48 result=42 outcome=trap rejected=384":
        raise RuntimeError(f"Unexpected Wasm image check: {report}")
    verify.run([*command, mutations[0]], cwd=SOURCE, env=env, expected=(1,))
    print(report, flush=True)


def call_profiles(entry, env, out, mains):
    """A candidate has a checked source graph. Publication and both launches still have to agree."""
    manifest = out / "call-roots"
    manifest.write_text("".join(f"{p.parent}\n" for p in mains))
    results = verify.run([*entry, "--call-roots", manifest], cwd=SOURCE, env=env).splitlines()
    known = {"missing-build", "build", "source-kind", "product", "resolution", "candidate", "local-loop"}
    if len(results) != len(mains) or not set(results) <= known:
        raise RuntimeError("Incomplete call-source inventory")
    return results


def construction_main(omega):
    # Only the repository-wide fixture needs discovery. Explicit workloads
    # are identified by the checked product and rechecked against their bytes.
    paths = [omega / path for path in CONSTRUCTION_MAINS if (omega / path).is_file()]
    if len(paths) != 1 or paths[0].resolve(strict=True) != paths[0]:
        raise RuntimeError("Expected exactly one regular Construction application")
    return paths[0]


def service_profiles(entry, env, out, mains, *, products=False):
    """Measure literal Build selection separately from source and executable coverage."""
    manifest = out / "service-roots"
    manifest.write_text("".join(f"{p.parent}\n" for p in mains))
    option = "--service-products" if products else "--service-roots"
    results = verify.run([*entry, option, manifest], cwd=SOURCE, env=env).splitlines()
    known = {"missing-build", "build", "entry", "exit", "console", "output"}
    if products:
        known.update(("construction-console", "hosted-cli"))
    if len(results) != len(mains) or not set(results) <= known:
        raise RuntimeError("Incomplete service selection inventory")
    return results


def construction_controls(entry, env, out, omega):
    # An unrelated application can select the same console services.
    # Conversely a move never waives the constructor's source and SDK checks.
    root = out / "construction-products"
    root.mkdir()
    current = construction_main(omega)
    moved = root / "moved/main.omg"
    other = root / "other/main.omg"
    build = current.with_name("build.omg").read_bytes()
    for file, data in ((moved, build), (other, build.replace(b'"omega_construction"', b'"other"'))):
        file.parent.mkdir()
        file.with_name("build.omg").write_bytes(data)
    mains = [current, moved, other]
    if service_profiles(entry, env, out, mains) != ["console"] * 3:
        raise RuntimeError("Construction controls require three identical service selections")
    if service_profiles(entry, env, out, mains, products=True) != [
            "construction-console", "construction-console", "console"]:
        raise RuntimeError("Construction selection must follow the checked product")
    print("Checked Construction product after a move and distinguished a renamed console Build.", flush=True)


def compare_services(entry, env, build, profile, published, root, control):
    args = ["--service-translation", build, root, published, control]
    result = verify.run([*entry, *args], cwd=SOURCE, env=env).strip()
    count = {"exit": 2, "console": 13, "output": 13}[profile]
    if not re.fullmatch(f"service-translation profile={profile} boundaries={count} machines=[1-9][0-9]*", result):
        raise RuntimeError(f"Missing service translation check for {build}")
    print(result, flush=True)


def source_snapshot(root):
    """Separate the host's exact input check from the theorem about tokenization."""
    files = {}
    for path in root.rglob("*"):
        if path.is_symlink():
            raise ValueError(f"Unsupported link in call package: {path}")
        if path.suffix == ".omg" and path.is_file():
            files[path.relative_to(root)] = path.read_bytes()
    return files


def compare_publication(entry, env, stage, root):
    args = ["--call-translation", root, (stage / "published.entry").read_text(),
            stage / "published.control"]
    result = verify.run([*entry, *args], cwd=SOURCE, env=env).strip()
    if not re.fullmatch(r"call-translation machines=[1-9][0-9]* calls=[0-9]+", result):
        raise RuntimeError(f"Missing source translation check for {root}")
    print(result, flush=True)


def loop_library(omega, env):
    """Pin the one permitted import, its dependency and package map on the actual compiler path."""
    library = Path(env.get("OMEGA_LIBRARY_ROOT", omega / "source/library"))
    if not library.is_absolute():
        raise RuntimeError("Local loop qualification needs an absolute library root")
    library = library.resolve(strict=True)
    pending = {"core/numeric/integer.omg", "core/numeric/numeric_policy.omg", "packages.tsv"}
    manifest = SOURCE / "examples/construction-host/support.sha256"
    for line in manifest.read_text().splitlines():
        digest, name = line.split()
        if name not in pending:
            continue
        path = library / name
        if (path.resolve() != path or not path.is_file()
                or hashlib.sha256(path.read_bytes()).hexdigest() != digest):
            raise RuntimeError(f"Unreviewed loop library input: {name}")
        pending.remove(name)
    if pending:
        raise RuntimeError(f"Incomplete loop library review: {sorted(pending)}")
    return {**env, "OMEGA_LIBRARY_ROOT": str(library)}


def check_console_adapter(lean, omega, env, build):
    abi = omega / "source-rust/subsystems/compiler/psi-to-native/targets/runtime-abi/src/descriptor_io.rs"
    return verify.run([lean, "-DwarningAsError=true", "--run", "PsiConstructionAdapterCheck.lean",
                       build, abi], cwd=SOURCE, env=env).strip()


def construction_library(omega, env):
    """Require the actual reviewed provider inputs on publication, direct launch and reload."""
    root = Path(env.get("OMEGA_LIBRARY_ROOT", omega / "source/library"))
    if not root.is_absolute():
        raise RuntimeError("Construction needs an absolute SDK path")
    root = root.resolve(strict=True)
    example = SOURCE / "examples/construction-host"
    expected = {}
    for inventory, base in (("support.sha256", root), ("inventory.sha256", root / "system")):
        for line in (example / inventory).read_text().splitlines():
            digest, name = line.split()
            expected[base / name] = digest
    observed = {}
    for path in root.rglob("*"):
        if path.is_symlink():
            raise RuntimeError(f"Unsupported link in Construction SDK: {path}")
        if not path.is_dir():
            if path not in expected or not path.is_file():
                raise RuntimeError(f"Unexpected Construction SDK input: {path}")
            observed[path] = hashlib.sha256(path.read_bytes()).hexdigest()
    if observed != expected:
        raise RuntimeError("Missing or changed Construction SDK input")
    return {**env, "OMEGA_LIBRARY_ROOT": str(root)}


def compare_loop(entry, env, stage, root, published):
    args = ["--loop-translation", root, (stage / "published.entry").read_text(),
            published, stage / "published.control"]
    result = verify.run([*entry, *args], cwd=SOURCE, env=env).strip()
    if not re.fullmatch(r"loop-translation states=[1-9][0-9]* points=[1-9][0-9]*", result):
        raise RuntimeError(f"Missing loop translation check for {root}")
    print(result, flush=True)


def paired_workload(omega, binary, entry, env, out, main, profile):
    source = main.relative_to(omega)
    before = source_snapshot(main.parent)
    [service] = service_profiles(entry, env, out, [main], products=True)
    if service == "hosted-cli":
        raise RuntimeError("Hosted CLI requires the reviewed application root, producer and receiver")
    if source == HOSTED_MAIN:
        raise RuntimeError("Unreviewed hosted CLI Build or entry")
    construction = service == "construction-console"
    if source in CONSTRUCTION_MAINS and not construction:
        raise RuntimeError("Construction requires the full console service Build")
    if construction:
        service = "console"
        env = construction_library(omega, env)
        provider = Path(env["OMEGA_LIBRARY_ROOT"]) / "system/build.omg"
        print(check_console_adapter(entry[0], omega, env, provider), flush=True)
    candidate = profile == "candidate"
    loops = profile == "local-loop"
    if loops:
        env = loop_library(omega, env)
    selected = service in ("exit", "console", "output")
    build = main.with_name("build.omg")
    status, report = publish_sample(omega, binary, binary, main, out, 3600, control=True,
                                    compiler_env=env if loops or construction else None)
    if status != "report":
        raise RuntimeError(f"{source}: {status} {report}")
    published = (out / "images" / source).with_suffix(".psi")
    summary = projection(report).partition(" layout=")[0].partition(" map=")[0]
    print(f"{source} bytes={published.stat().st_size} {summary}", flush=True)
    if source_snapshot(main.parent) != before:
        raise RuntimeError(f"Package changed during publication: {source}")
    if selected:
        compare_services(entry, env, build, service, published, (out / "published.entry").read_text(),
                         out / "published.control")
    if construction:
        print(verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiConstructionCheck.lean",
                          main.parent, published], cwd=SOURCE, env=env).strip(), flush=True)
    if candidate:
        compare_publication(entry, env, out, main.parent)
    if loops:
        loop_library(omega, env)
        compare_loop(entry, env, out, main.parent, published)
    direct, saved = installed_sample(omega, binary, entry, env, out, source, report, published,
                                     3600, split=True, control=True, calls=candidate, services=selected,
                                     loops=loops, construction=construction)
    print(f"{source} direct={direct} saved={saved}", flush=True)
    if (direct, saved) != ("checked", "checked"):
        raise RuntimeError(f"Missing paired installation for {source}")
    if construction:
        construction_library(omega, env)
    if source_snapshot(main.parent) != before:
        raise RuntimeError(f"Package changed during qualification: {source}")
    if selected:
        print(f"service-build=checked profile={service} direct+saved", flush=True)
        if construction:
            print("construction-waits=checked direct+saved console-selector=checked", flush=True)
    if loops:
        loop_library(omega, env)
    control = (out / "published.control").read_text()
    result = "call-source=checked" if candidate else f"call-source=outside-{profile}"
    if loops:
        result = "loop-source=checked"
    origin = " exit-bytes=checked" if " exits=" in report else " boundary-table=empty"
    print(f"{result}{origin} {PUBLICATION_CHECKS} control=checked machines={control.count(';') + 1} "
          f"blocks={control.count('/')} sites={control.count(',')} direct_calls={control.count(',c:')}",
          flush=True)
    return projection(report)


def explicit_workloads(omega, binary, entry, env, out, paths):
    """Share the reviewed checker, never a prior publication or installation."""
    import tempfile

    mains = [(omega / path).resolve(strict=True) for path in paths]
    if not mains or any(p.name != "main.omg" or not p.is_file() or not p.is_relative_to(omega)
                        for p in mains):
        raise ValueError("Expected a main.omg under Omega for each workload")
    if len(mains) != len(set(mains)):
        raise ValueError("Duplicate workload")
    failures = []
    for main in mains:
        with tempfile.TemporaryDirectory(dir=out) as folder:
            stage = Path(folder)
            [profile] = call_profiles(entry, env, stage, [main])
            try:
                result = paired_workload(omega, binary, entry, env, stage, main, profile)
            except RuntimeError as err:
                if len(mains) == 1:
                    raise
                failures.append(main.relative_to(omega))
                print(f"{failures[-1]} refused {err}", flush=True)
            else:
                if len(mains) == 1:
                    return result
    print(f"Paired installations {len(mains)-len(failures)}/{len(mains)}", flush=True)
    if failures:
        raise RuntimeError(f"Workloads without paired verification: {', '.join(map(str, failures))}")


# The declaration review is independent of this particular release.
# Qualifying its two ordinary execution paths also requires the reviewed
# producer, the full publication, and a separately supplied receiver pin.
CLI_RELEASE = "5064697c77583cd4dded0f55937588db98216e2939cff78890632db7ea731123"
CLI_IMAGE = "d891b0d57f3a4dd27a74f0ffb232d9d5417836af2de61496e8b298a21e450b4a"
CLI_BYTES = 190137185


def checked_file(path, expected):
    if path.resolve(strict=True) != path or not path.is_file():
        raise RuntimeError(f"Expected a regular reviewed file at {path}")
    with path.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != expected:
            raise RuntimeError(f"Unreviewed hosted CLI identity at {path}")


def receiver_authority(env):
    lock = Path(env.get("OMEGA_HOST_PACKAGE_LOCK", ""))
    pin = env.get("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", "")
    if (not lock.is_absolute() or lock.resolve(strict=True) != lock or not lock.is_file()
            or not re.fullmatch("[0-9a-f]{64}", pin)):
        raise RuntimeError("Expected an absolute independent receiver lock and approved BLAKE3 pin")
    return lock, pin


def hosted_publication(omega, binary, stage, env):
    """Publish before execution. Never take a launch receipt as the independent input."""
    checked_file(binary, CLI_RELEASE)
    producer = env.copy()
    for key in ("OMEGA_HOST_PACKAGE_LOCK", "OMEGA_HOST_PACKAGE_LOCK_BLAKE3"):
        producer.pop(key, None)
    producer["OMEGA_LIBRARY_ROOT"] = str(omega / "source/library")
    status, report = publish_sample(omega, binary, binary, omega / HOSTED_MAIN, stage, 3600,
                                    control=True, compiler_env=producer, limit=CLI_BYTES)
    if status != "report":
        raise RuntimeError(f"Hosted CLI publication failed {status} {report}")
    image = (stage / "images" / HOSTED_MAIN).with_suffix(".psi")
    checked_file(image, CLI_IMAGE)
    if (stage / "published.entry").read_text() != "1":
        raise RuntimeError("The hosted CLI did not publish entry 1")
    (stage / "published.rows").write_text(projection(report) + "\n")
    return image, producer


def hosted_pair(omega, binary, stage, entry, env, image, producer, lock, pin):
    """Check the actual Rust build and both installations in a private directory."""
    import subprocess

    checked_file(binary, CLI_RELEASE)
    checked_file(image, CLI_IMAGE)
    approved = stage / "approved"
    approved.write_bytes(bytes.fromhex(pin))
    admission = verify.run([*entry, "--cli-admission", omega, image, lock, approved],
                           cwd=SOURCE, env=env)
    print(admission.strip(), flush=True)

    def launch(mode, cwd, runtime, program):
        folder = stage / mode
        folder.mkdir()
        checked_file(binary, CLI_RELEASE)
        checked_file(image, CLI_IMAGE)
        runtime = {**runtime, **dict.fromkeys(("TMPDIR", "TMP", "TEMP"), str(folder))}
        result = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64", *program, "--", "--help"],
                                cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, env=runtime, timeout=3600)
        copies = list(folder.glob("omega-run-*/program.oterm"))
        if result.returncode or len(copies) != 1:
            raise RuntimeError(f"Hosted CLI {mode} refused {result.stderr[:400]!r}")
        checked_file(copies[0], CLI_IMAGE)
        return copies[0].parent

    direct = launch("direct", omega, producer, [HOSTED_MAIN.with_name("build.omg")])
    receiver = {**env, "OMEGA_LIBRARY_ROOT": str(stage / "absent-sdk"),
                "OMEGA_HOST_PACKAGE_LOCK": str(lock), "OMEGA_HOST_PACKAGE_LOCK_BLAKE3": pin}
    saved = launch("saved", image.parent, receiver,
                   ["--max-psi-input-bytes", str(CLI_BYTES), image.name])
    result = verify.run([*entry, "--cli-snapshot", image, stage / "published.rows",
                         stage / "published.control", saved, lock, approved, direct, omega],
                        cwd=SOURCE, env=env)
    checked_file(binary, CLI_RELEASE)
    checked_file(image, CLI_IMAGE)
    psi_cli_host.review_launch(omega)
    print(result.strip(), flush=True)
    print("hosted-cli compiler=rust direct=checked saved=checked scope=rust-cli-model", flush=True)


def check_workload(lean, check_theorems, args):
    """Check requested workloads or survey both corpora and require every candidate to pair."""
    if len(args) < 2:
        raise ValueError("Usage: --psi-workload OMEGA OMEGA_BINARY [MAIN ...]")
    omega, binary = (Path(path).resolve(strict=True) for path in args[:2])
    check_boundary()
    requested = [(omega / p).resolve(strict=True) for p in args[2:]]
    if len(set(requested)) != len(requested):
        raise ValueError("Duplicate workload")
    hosted = omega / HOSTED_MAIN in requested
    current = hosted and not psi_cli_host.historical_serial(omega)
    if current:
        psi_cli_host.review_launch(omega)
        checked_file(binary, CLI_RELEASE)
        lock, pin = receiver_authority(os.environ)
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck",
                                    build=current) as (out, env, native):
        entry = native if current else replay_entry(lean, env, out)
        if not requested:
            review_cli(lean, env, omega)
        elif hosted:
            print(verify.run([*entry, "--hosted-cli", (omega / HOSTED_MAIN).parent],
                             cwd=SOURCE, env=env).strip(), flush=True)
            sdk = Path(env.get("OMEGA_LIBRARY_ROOT", omega / "source/library"))
            if not sdk.is_absolute():
                raise RuntimeError("Expected an absolute SDK path for the hosted CLI")
            # Bind the exact files being reviewed, including the selected SDK.
            # Neither reviewed sources nor a matching product grant a launch.
            if current:
                if sdk != omega / "source/library":
                    raise RuntimeError("Expected the SDK of the reviewed Rust CLI receiver")
                receiver_sources(lean, env, out, omega)
                psi_cli_host.review_launch(omega)
                image, producer = hosted_publication(omega, binary, out, env)
                hosted_pair(omega, binary, out, native, env, image, producer, lock, pin)
                requested.remove(omega / HOSTED_MAIN)
                if not requested:
                    return
                host_projection(lean, env, out, omega, mandatory=True)
                return explicit_workloads(omega, binary, replay_entry(lean, env, out), env, out, requested)
            psi_cli_host.review(omega, sdk)
            run = [lean, "-DwarningAsError=true", "--run"]
            for command in (["PsiArgumentCheck.lean", omega, sdk],
                            ["PsiCliServicesCheck.lean", omega, sdk],
                            ["PsiCliStorageCheck.lean", omega]):
                print(verify.run([*run, *command], cwd=SOURCE, env=env).strip(), flush=True)
            wire = omega / "source/subsystems/compiler/psi/artifact/wire/codecs/sections/structure"
            review_self_publication(lean, env, out, omega, wire / "machine_body_catalog.omg")
            cli_runtime_controls(lean, env, out, omega)
            output = verify.run([*run, "PsiCliOutputCheck.lean", omega], cwd=SOURCE, env=env)
            psi_cli_host.finish(psi_cli_host.review(omega, sdk, report=True), output)
        host_projection(lean, env, out, omega, mandatory=True)
        if args[2:]:
            return explicit_workloads(omega, binary, entry, env, out, args[2:])
        for corpus in ("samples/programs", "source/application"):
            root = omega / corpus
            mains = sorted(p for p in root.rglob("main.omg")
                           if corpus != "source/application" or "tests" not in p.relative_to(root).parts)
            if not mains:
                raise RuntimeError(f"Missing {corpus} corpus")
            profiles = call_profiles(entry, env, out, mains)
            services = service_profiles(entry, env, out, mains)
            print(f"{corpus} Build selections only {dict(sorted(Counter(services).items()))}", flush=True)
            print(f"{corpus} source classifications {dict(sorted(Counter(profiles).items()))}", flush=True)
            for main, profile in zip(mains, profiles):
                if profile in ("candidate", "local-loop"):
                    paired_workload(omega, binary, entry, env, out, main, profile)
            print(f"{corpus} paired call-source {profiles.count('candidate')}/{len(mains)}", flush=True)
            print(f"{corpus} paired loop-source {profiles.count('local-loop')}/{len(mains)}", flush=True)
            total = profiles.count("candidate") + profiles.count("local-loop")
            print(f"{corpus} paired local sources {total}/{len(mains)}", flush=True)


def call_controls(entry, env, out):
    """Mutate only the package behind a fixed, internally consistent pair of reports."""
    root = out / "calls"
    root.mkdir()
    build, main, left, right = (root / f"{p}.omg" for p in ("build", "main", "a", "b"))
    build.write_text('use main.omg as app; machine build(builder: @mutable BuildPlan) { '
                     'builder.product = BuildProduct::Application { name: "calls" }; '
                     'Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main); }\n')
    main.write_text("use a.omg as p; use b.omg as q; "
                    "machine main() { |p|::worker(); |q|::worker(); |p|::worker(); }\n")
    left.write_text("use b.omg as p; machine worker() { |p|::worker(); }\n")
    right.write_text("machine worker() {}\n")
    report, dispatch, code, vm, image = (out / f"calls.{name}" for name in
                                         ("rows", "dispatch", "sites", "vm", "image"))
    image.write_bytes(b"call checker fixture")
    layout = "1:0:2:3:2,2:4:3,3:6"
    report.write_text("psisync-v6.1 report rows=7 obligations=0 first_row=0 first_tag=0 "
                      f"layout={layout} map=" + "00" * 7)
    dispatch.write_text(f"psisync-v6.4 dispatch entry=1 graph={layout} pairs=" + "0000" * 7)
    code.write_text("psi control-v1 1:1:0/1,c:2,c:3,c:2,u;2:1:0/1,c:3,u;3:1:0/1,u")
    vm.write_text("psi vm-v1 1:1/c:1,c:2,c:1,u;2:1/c:2,u;3:1/u")
    before = [*entry, "--call-translation", root, "1", code]
    pair = [*entry, "--call-source", root, "--control", code, vm, report, dispatch,
            "1", image, image, dispatch, image]
    if verify.run(before, cwd=SOURCE, env=env).strip() != "call-translation machines=3 calls=4":
        raise RuntimeError("Missing exact source calls before installation")
    # Matching source, control and dispatch cannot certify arbitrary bytes.
    verify.run(pair, cwd=SOURCE, env=env, expected=(1,))
    verify.run([*before[:-2], "2", code], cwd=SOURCE, env=env, expected=(1,))
    # Mark even a dormant machine may-block without changing any user call.
    sites = code.read_text()
    code.write_text(sites + ";4:1:1/1,u")
    reason = verify.run(before, cwd=SOURCE, env=env, expected=(1,))
    if "Source and publication disagree" not in reason:
        raise RuntimeError(f"Unexpected declaration failure: {reason}")
    code.write_text(sites)
    verify.run([*entry, "--call-source", root, report, dispatch], cwd=SOURCE, env=env, expected=(1,))
    call_mutations(root, before, "Source and publication disagree", env)
    print("Rejected a different entry, dormant declaration, report-only replay, fake image and "
          "11 package changes.", flush=True)
    return main


def call_mutations(root, args, expected, env):
    build, main, left, right = (root / f"{p}.omg" for p in ("build", "main", "a", "b"))
    text = main.read_text()
    mutations = (
        (main, text.replace("|p|", "|q|", 1)),           # another valid local worker
        (main, text.replace(" |p|::worker();", "", 1)),  # multiplicity
        (left, left.read_text().replace("b.omg", "a.omg")),  # changed local scope
        (left, "machine worker() { |q|::worker(); }"),   # inherited alias
        (main, text.replace("as q", "as p")),             # duplicate alias
        (main, text.replace("b.omg", "missing.omg")),
        (main, text.replace("a.omg", "{other}/a.omg")),
        (right, right.read_text() + "machine worker() {}"),
        (right, right.read_text() + "machine hidden() { cell.value.load(Receive); }"),
        (build, build.read_text().replace("|app|::main", "|app|::other")),
        (build, build.read_text().replace("linux_x86_64", "linux_arm64")),
    )
    for file, changed in mutations:
        original = file.read_text()
        file.write_text(changed)
        try:
            reason = verify.run(args, cwd=SOURCE, env=env, expected=(1,))
            if expected not in reason and "Unsupported source package" not in reason:
                raise RuntimeError(f"Unexpected call rejection: {reason}")
        finally:
            file.write_text(original)


def loop_controls(omega, binary, entry, env, out):
    """Check the real optimized loop and distinguish source, image and installation failures."""
    import shutil

    main = omega / "samples/programs/arithmetic/wrapping_collatz_max/main.omg"
    source_result = verify.run([entry[0], "-DwarningAsError=true", "--run",
                                "PsiLoopSourceCheck.lean", main], cwd=SOURCE, env=env)
    print(source_result.strip(), flush=True)
    if not binary:
        return
    stage = out / "loops"
    stage.mkdir()
    if call_profiles(entry, env, stage, [main]) != ["local-loop"]:
        raise RuntimeError("Loop lost its independent source classification")
    paired_workload(omega, binary, entry, env, stage, main, "local-loop")
    image = (stage / "images" / main.relative_to(omega)).with_suffix(".psi")
    empty = verify.run([entry[0], "-DwarningAsError=true", "--run", "PsiExitBytesCheck.lean",
                        "--empty", image], cwd=SOURCE, env=env).strip()
    if not re.fullmatch(r"empty-entry=1 count-offset=[1-9][0-9]* rejected=32", empty):
        raise RuntimeError(f"Missing loop catalog evidence: {empty}")
    print(empty, flush=True)
    code = stage / "published.control"
    issued = code.read_text()
    package = stage / "package"
    package.mkdir()
    for name in ("build.omg", "main.omg"):
        shutil.copyfile(main.with_name(name), package / name)
    command = [*entry, "--loop-translation", package, "1", image, code]
    verify.run(command, cwd=SOURCE, env=env)

    def reject(reason):
        output = verify.run(command, cwd=SOURCE, env=env, expected=(1,))
        if reason not in output:
            raise RuntimeError(f"Unexpected loop refusal: {output}")

    changed = stage / "changed.control"
    command[-1] = changed
    # Keep all names, IDs and the image. Change a dormant operation,
    # reverse one arm, misroute a scalar call or erase a source event.
    edits = [
        (r"q:(\d+):(\d+):(\d+):(\d+)", r"q:\1:\4:\3:\2"),
        (r"c:13,", "c:14,"),
        (r"c:20,l,c:19,", "c:19,l,c:20,"),
        (r"1:1:0/1,l,j:1:2", "1:1:0/1,l,j:1:1"),
        (r"2:1:0/1,j:1:2", "2:1:0/1,u"),
        (r"c:2,u;", "c:2,r;"),
    ]
    trials = [re.sub(pattern, replacement, issued, count=1) for pattern, replacement in edits]
    prefix, last = issued.rsplit(";", 1)
    trials.extend(prefix + ";" + last.replace(":0/1,", token, 1)
                  for token in (":1/1,", ":0/1,e:71,", ":0/1,b:1,"))
    if len(set(trials)) != len(trials) or issued in trials:
        raise RuntimeError("Review loop control mutations against the new layout")
    for trial in trials:
        changed.write_text(trial)
        reject("Loop source and publication disagree")
    command[-1] = code
    # Both sources are in the grammar. They must not justify the same code.
    body = (package / "main.omg").read_text()
    (package / "main.omg").write_text(body.replace("n >> 1", "n + 1"))
    reject("Loop source and publication disagree")
    (package / "main.omg").write_text(body)
    (package / "hidden.omg").write_text("machine hidden() {}")
    reject("Unsupported loop package")
    verify.run([*entry, "--loop-source", main.parent, code, image],
               cwd=SOURCE, env=env, expected=(1,))
    # Change each possible library input in an isolated copy. The same
    # valid application must never authorize a replacement import.
    library = stage / "library"
    actual = Path(loop_library(omega, env)["OMEGA_LIBRARY_ROOT"])
    files = ("core/numeric/integer.omg", "core/numeric/numeric_policy.omg", "packages.tsv")
    for name in files:
        (library / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(actual / name, library / name)
    isolated = {**env, "OMEGA_LIBRARY_ROOT": str(library)}
    loop_library(omega, isolated)
    for name in files:
        path = library / name
        original = path.read_bytes()
        path.write_bytes(original + b"\n")
        try:
            loop_library(omega, isolated)
        except RuntimeError as error:
            if str(error) != f"Unreviewed loop library input: {name}":
                raise
        else:
            raise RuntimeError(f"Accepted changed numeric library: {name}")
        path.write_bytes(original)
    print(f"Rejected {len(trials)} control changes, a different loop, an extra product, "
          "missing installation evidence and three library substitutions.", flush=True)


def check_mandatory(lean, check_theorems, args):
    """Review the mandatory host and replay independently of older split-mode pins."""
    if len(args) not in (1, 2):
        raise ValueError("Usage: --psi-mandatory OMEGA [OMEGA_BINARY]")
    check_boundary()
    omega = Path(args[0]).resolve(strict=True)
    with psi_extension.checked_host(lean, check_theorems, HOST_MODULES, "PsiCompatibilityCheck") as (
            out, env, _):
        entry = replay_entry(lean, env, out)
        host_projection(lean, env, out, omega, mandatory=True)
        wasm_image_controls(lean, env, out, omega)
        dispatch_controls(entry, env, out)
        control_checks(entry, env, out)
        construction_controls(entry, env, out, omega)
        print(check_console_adapter(lean, omega, env,
                                    SOURCE / "examples/construction-host/build.omg"), flush=True)
        print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiConstructionCheck.lean",
                          construction_main(omega).parent], cwd=SOURCE, env=env).strip(), flush=True)
        calls = call_controls(entry, env, out)
        loop_controls(omega, Path(args[1]).resolve(strict=True) if len(args) == 2 else None,
                      entry, env, out)
        print("Reviewed mandatory source pins, serial invocation and installation replay.")
        if len(args) == 2:
            binary = Path(args[1]).resolve(strict=True)
            mandatory_controls(omega, binary, entry, env, out)
            service_controls(omega, binary, entry, env, out)
            # Use a real compilation of the restored same-named worker package.
            paired_workload(out, binary, entry, env, out, calls, "candidate")
            # Require a real program too. Its sealed primitive precedes
            # the public use in the emitted control rather than following it.
            sample = omega / "samples/programs/algorithms/dijkstra_binary_heap/main.omg"
            [profile] = call_profiles(entry, env, out, [sample])
            report = paired_workload(omega, binary, entry, env, out, sample, profile)
            inactive_targets(entry, env, out, sample,
                             (out / "images" / sample.relative_to(omega)).with_suffix(".psi"))
            reverse = re.search(r" exits=([1-9][0-9]*):([1-9][0-9]*),\2:\2 ", report)
            if not reverse or reverse[1] == reverse[2]:
                raise RuntimeError("Dijkstra lost the primitive-first exit control")


def scalar_output(lean, env, compiler):
    command = [lean, "-DwarningAsError=true", "--run", "PsiScalarOutputCheck.lean", compiler]
    print(verify.run(command, cwd=SOURCE, env=env).strip(), flush=True)


def review_self_publication(lean, env, out, omega, wire, *, hosted=False):
    changes = (
        (0, "site.tag == 35u8 && calls.length != 0", "site.tag == 35u8"),
        (0, "site.tag == 35u8 && calls.length != 0", "calls.length != 0"),
        (0, "exec_with_requests(semantic, summary, tables, vm, calls, pending)",
         "exec_with_requests(semantic, summary, tables, vm, other, pending)"),
        (0, "false -> step_until_event(semantic, summary, tables, vm, calls, pending)",
         "false -> step_until_event(semantic, summary, tables, vm, other, pending)"),
        (0, "!|requests|::selected(calls, key) ||", "false ||"),
        (0, "vm.frames[fidx].op_offset = after;", "vm.frames[fidx].op_offset = before;"),
        (0, "matches_sync_obligation_count(semantic, selected, tables, calls.length)",
         "matches_sync_obligation_count(semantic, selected, tables, 0)"),
        (0, "push_call_frame(semantic, @tables.machines[..mcount], stypes, vm, callee_id.value,",
         "push_call_frame(semantic, @tables.machines[..mcount], stypes, vm, 1u64,"),
        (1, "op_tag == 35u8 -> {", "op_tag != 35u8 -> {"),
    )
    publication_controls(lean, env, out, omega, wire, SOURCE, changes, hosted=hosted)


def review_construction_publication(lean, env, out, omega, wire):
    """Replay the fixed 4829b146 controls only after the 210-file review."""
    snapshot = SOURCE / "regression/4829b146"
    # These sources from omega-proofs 12d5c415 predate request-bearing
    # records. A host update must also replace the publication review.
    expected = {
        SOURCE / "PSISYNC-MANDATORY.sha256": "c97159e04b8a59eacd2cc3192d7611e5082d327d31904b244108d367ab0cf575",
        snapshot / "PsiSelfFetchCheck.lean": "262132d06aec3becd2b607b070109501745772d3aab4d9161fc9f7cc9d5ba018",
        snapshot / "PsiSelfPublicationCheck.lean": "e871f3c48e35f56a8f31cc1219361fa8c4491786245132f2f32dfaed39400fc5",
    }
    for path, digest in expected.items():
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Changed Construction review input: {path.name}")
    changes = (
        (0, "push_call_frame(semantic, @tables.machines[..mcount], vm, callee_id.value,",
         "push_call_frame(semantic, @tables.machines[..mcount], vm, 1u64,"),
    )
    publication_controls(lean, env, out, omega, wire, snapshot, changes)


def publication_controls(lean, env, out, omega, wire, checks, specific, *, hosted=False):
    engine = omega / "source/subsystems/interpreter/engine.omg"
    command = [lean, "-DwarningAsError=true", "--run", checks / "PsiSelfFetchCheck.lean"]
    print(verify.run([*command, engine, wire], cwd=SOURCE, env=env).strip(), flush=True)
    changes = (
        (0, "tag == 33u8 || tag == 34u8", "tag == 35u8 || tag == 34u8"),
        (0, "tag <= 118u8 -> true", "tag <= 119u8 -> true"),
        (0, "tag == 16u8 || tag == 18u8", "tag == 16u8 || tag == 17u8"),
        (0, "site.crossing = trailer.present;", "site.crossing = false;"),
        (0, "call.offset <= site.trailer_offset", "true"),
        (0, "bid.value == target_block_id", "true"),
        (0, "expected.value != ocnt.value", "false"),
        (0, "indexed.offset != r.offset", "false"),
        (0, "ops_remaining = ocnt.value as u64;", "ops_remaining = 0u64;"),
        (0, "!admitted_operation(site, semantic, machines) -> yield_op(", "false -> yield_op("),
        (0, "&& !assembly.value", "&& true"),
        (0, "frame.ops_remaining - 1u64;", "frame.ops_remaining;"),
        (0, "r.offset = site.payload;", "r.offset = frame.op_offset;"),
        (0, "ttag.status != |codec|::CODEC_OK -> yield_op(", "false -> yield_op("),
        (1, "op_tag == 145u8 || op_tag == 158u8 -> {", "op_tag == 1u8 || op_tag == 158u8 -> {"),
        *specific,
    )
    for index, old, new in changes:
        paths = [engine, wire]
        source = paths[index].read_text()
        if source.count(old) != 1:
            raise ValueError(f"Expected one fetch control: {old}")
        altered = out / "changed-fetch.omg"
        altered.write_text(source.replace(old, new))
        paths[index] = altered
        message = verify.run([*command, *paths], cwd=SOURCE, env=env, expected=(1,))
        if "Changed self-host fetch policy" not in message:
            raise RuntimeError(f"Unexpected fetch rejection: {message}")
    print(f"Rejected {len(changes)} self-host dispatch and wire substitutions.", flush=True)
    publication = [lean, "-DwarningAsError=true", "--run", checks / "PsiSelfPublicationCheck.lean",
                   *(["--hosted"] if hosted else []), omega]
    print(verify.run(publication, cwd=SOURCE, env=env).strip(), flush=True)


def review_host_files(omega, manifest, expected):
    """Require the full reviewed set, even after a partial source move."""
    remaining = set(expected)
    changed, unavailable = [], []
    for line in manifest.read_text().splitlines():
        digest, name = line.split()
        file = omega / name
        # Never read a path supplied by a duplicate or unexpected row.
        if file not in remaining:
            raise RuntimeError(f"Review the hosted admission boundary: {name}")
        remaining.remove(file)
        try:
            if file.is_symlink() or not file.is_file():
                unavailable.append(name)
            elif digest != hashlib.sha256(file.read_bytes()).hexdigest():
                changed.append(name)
        except OSError:
            unavailable.append(name)
    if remaining:
        raise RuntimeError(f"Unreviewed hosted admission sources: {sorted(remaining)}")
    if changed or unavailable:
        first = (changed or unavailable)[0]
        detail = f" first_unavailable={unavailable[0]}" if unavailable else ""
        raise RuntimeError(f"Review the hosted admission boundary: {first} "
                           f"changed={len(changed)} unavailable={len(unavailable)}{detail}")


def host_projection(lean, env, out, omega, *, split=False, mandatory=False):
    # Review tripwire for changes to the unproved implementation. This
    # neither verifies rustc nor establishes that a supplied binary is fresh.
    root = omega / "source-rust/subsystems"
    execution = root / "interpreter/host/src/execution"
    path = execution / "serial.rs"
    expected = {root / "compiler/psi/artifact/codec/synchronization.rs",
                root / "interpreter/embedding/instance/instance.rs",
                root / "compiler/psi/execution/callable_values.rs",
                root / "compiler/psi/semantics/src/invocations/entry_values.rs",
                root / "interpreter/instructions/calls/calls.rs",
                root / "compiler/psi/machines/primitives/atomic.rs",
                root / "interpreter/instructions/execution/atomic_operations.rs",
                root / "interpreter/instructions/structural/establishment.rs",
                root / "interpreter/memory/primitives/primitive_storage/access.rs",
                root / "interpreter/memory/primitives/primitive_storage/operations.rs",
                root / "interpreter/memory/primitives/scalar_storage.rs",
                root / "interpreter/numeric-imports/numeric_imports.rs",
                execution / "host_imports/clock/clock.rs", execution / "execution.rs",
                execution / "host_imports/host_imports.rs", path}
    manifest = "PSISYNC-HOST.sha256"
    if split or mandatory:
        manifest = "PSISYNC-HOST-SPLIT.sha256"
        policies = (root / "compiler/foundation/language-core/src/atomic/atomic.rs",
                    root / "compiler/psi/artifact/wire/src/codecs/block_wire/atomic_operations.rs",
                    omega / "source/subsystems/compiler/psi/artifact/wire/machine_body_catalog.omg",
                    root / "compiler/psi/artifact/codec/synchronization.rs",
                    root / "interpreter/instructions/execution/atomic_operations.rs",
                    root / "interpreter/memory/primitives/component_scalar_loans.rs")
        expected.update(policies)
        expected.update({root / "interpreter/host/host.rs",
                         omega / "source-rust/application/src/execution/execution.rs"})
    if mandatory:
        manifest = "PSISYNC-MANDATORY.sha256"
        # The independently decoded PSIART prefix has to track the
        # production schema even when the envelope marker is unchanged.
        expected.update(root / "compiler/psi/artifact" / path for path in (
            "codec/codec.rs",
            "publication/machine_provenance.rs",
            "publication/published_entry.rs",
            "wire/src/verification/obligation_evidence.rs",
            "wire/src/codecs/structural_wire/structural_result_wire.rs",
            "declaration-encoding/src/access/mode.rs",
            "declaration-encoding/src/terms/proposition.rs",
            "declaration-encoding/src/terms/integer.rs",
            "declaration-encoding/src/terms/scalar.rs",
            "callable-encoding/src/catalogs.rs",
            "callable-encoding/src/contracts.rs",
            "callable-encoding/src/proof_declarations.rs",
            "callable-encoding/src/reach.rs",
            "callable-encoding/src/results.rs",
            "declaration-encoding/src/crash_routes.rs",
            "declaration-encoding/src/invocations.rs",
            "declaration-encoding/src/places.rs",
            "declaration-encoding/src/structural_fields.rs",
            "declaration-encoding/src/terms/content.rs",
            "declaration-encoding/src/terms/table.rs",
            "wire/src/codecs/block_wire/block_wire.rs",
            "wire/src/codecs/block_wire/call_operations.rs",
            "wire/src/codecs/block_wire/scalar_operations.rs",
            "wire/src/codecs/block_wire/storage_operations.rs",
            "wire/src/codecs/module_wire/calls/calling_signature_wire.rs",
            "wire/src/codecs/module_wire/proofs/closed_conformance_wire.rs",
            "wire/src/codecs/module_wire/scalars/scalar_block_invariant_wire.rs",
            "wire/src/codecs/module_wire/storage/unoptimized_behavior_wire.rs",
            "wire/src/codecs/service_schema_wire.rs",
            "wire/src/codecs/structural_wire/structural_place_wire.rs",
            "wire/src/codecs/wire_fields.rs",
            "wire/src/semantic_module/machine_wire.rs",
            "wire/src/semantic_module/provider_candidate_wire.rs",
            "wire/src/foundation_validation/declarations/unoptimized_behavior.rs",
            "wire/src/semantic_module/semantic_module.rs",
            "wire/src/codecs/module_wire/module_wire.rs",
            "wire/src/codecs/module_wire/calls/callable_wire.rs",
            "wire/src/codecs/module_wire/proofs/proof_scope_wire.rs",
            "wire/src/codecs/module_wire/scalars/scalar_application_wire.rs",
            "wire/src/codecs/module_wire/scalars/scalar_condition_wire.rs",
            "wire/src/codecs/module_wire/scalars/folded_constant_wire.rs",
            "wire/src/codecs/term_wire.rs",
            "wire/src/codecs/structural_wire/structural_type_wire.rs",
            "wire/src/codecs/structural_wire/structural_field_wire.rs",
            "wire/src/codecs/structural_wire/structural_signature_wire.rs",
            "wire/src/codecs/block_wire/terminator_wire.rs",
            "callable-encoding/src/machine_declarations.rs",
            "callable-encoding/src/signatures.rs",
            "declaration-encoding/src/results.rs",
            "declaration-encoding/src/domains.rs",
            "declaration-encoding/src/content_projections.rs",
            "declaration-encoding/src/quotients.rs",
            "declaration-encoding/src/terms/scalar_types.rs",
            "declaration-encoding/src/wire.rs",
            "declaration-encoding/src/fields.rs",
        ))
        expected.update(omega / path for path in (
            "source-rust/subsystems/compiler/psi/interfaces/service-surface/service_surface.rs",
            "source-rust/subsystems/compiler/foundation/semantic-records/src/proposition/integer_types/integer_types.rs",
            "source-rust/subsystems/compiler/foundation/semantic-records/src/proposition/structural_path_encoding.rs",
            "source-rust/subsystems/compiler/psi-to-native/verification/runtime-publication/publication.rs",
            "source-rust/subsystems/compiler/psi-to-native/verification/runtime-publication/runtime_provisions.rs",
            "source-rust/subsystems/compiler/psi/artifact/optimization-selections/src/lib.rs",
            "source-rust/subsystems/compiler/psi/artifact/wire/src/sections/artifact_manifest.rs",
            "source-rust/subsystems/compiler/psi/artifact/wire/src/sections/debug_map.rs",
            "source-rust/subsystems/compiler/psi/artifact/wire/src/sections/optimization_execution.rs",
            "source-rust/subsystems/compiler/psi/identities/program/identity.rs",
            "source/application/commands/build_inputs.omg",
            "source/application/commands/build_sources.omg",
            "source/application/commands/local_build_imports.omg",
            "source/subsystems/compiler/source-to-psi/representations/checked-program/checked_program_verdict.omg",
            "source-rust/application/src/commands/inspect.rs",
            "source-rust/foundation/wire/src/crypto/blake3.rs",
            "source-rust/foundation/wire/src/digest_encoder.rs",
            "source-rust/subsystems/package-manager/dependencies/declarations/identity.rs",
            "source-rust/subsystems/package-manager/dependencies/prepare_project/prepare_project.rs",
            "source-rust/subsystems/package-manager/dependencies/source/acquisition.rs",
            "source-rust/subsystems/package-manager/source-acquisition/identity/git.rs",
            "source-rust/subsystems/package-manager/source-acquisition/identity/local.rs",
            "source-rust/subsystems/package-manager/source-acquisition/identity/mod.rs",
            "source-rust/foundation/record-storage/reader.rs",
            "source-rust/foundation/record-storage/writer.rs",
            "source-rust/foundation/record-storage/values.rs",
            "source-rust/foundation/record-storage/derive/derive.rs",
            "source-rust/subsystems/compiler/foundation/semantic-records/src/source/compiler_evaluation.rs",
            "source-rust/subsystems/compiler/foundation/source-provenance/source_provenance.rs",
            "source-rust/subsystems/compiler/psi/interfaces/boundary_machines.rs",
            "source-rust/subsystems/compiler/psi/semantics/src/invocations/calls/closed_conformances.rs",
            "source-rust/subsystems/interpreter/instructions/calls/boundary_calls.rs",
            "source-rust/subsystems/interpreter/embedding/instance/exit_admission_tests.rs",
            "source-rust/subsystems/interpreter/embedding/program/program.rs",
            "source-rust/subsystems/interpreter/instructions/activation/driver.rs",
            "source-rust/subsystems/interpreter/instructions/calls/frames.rs",
            "source-rust/subsystems/interpreter/instructions/execution/cursor.rs",
            "source-rust/subsystems/interpreter/instructions/execution/dispatch.rs",
            "source-rust/subsystems/interpreter/instructions/execution/projected.rs",
            "source-rust/subsystems/interpreter/instructions/execution/state.rs",
            "source-rust/subsystems/interpreter/instructions/frame_store.rs",
            "source-rust/subsystems/interpreter/memory/primitives/runtime_indexes.rs",
            "source-rust/subsystems/interpreter/instructions/vm.rs",
            "source-rust/subsystems/interpreter/instructions/vm/control.rs",
            "source-rust/subsystems/interpreter/instructions/terminators/completion.rs",
            "source-rust/subsystems/compiler/psi/machines/calls/invocations.rs",
            "source-rust/subsystems/compiler/psi/machines/terminator.rs",
            "source-rust/subsystems/compiler/psi/types/values.rs",
            "source-rust/subsystems/compiler/psi/machines/operation.rs",
            "source/application/commands/compile.omg",
            "source/application/commands/saved_psi.omg",
            "source/subsystems/compiler/psi/artifact/wire/declaration_foundations/entry_policy.omg",
            "source-rust/application/src/execution/retained_artifacts.rs",
            "source-rust/subsystems/compiler/psi/proofs/evidence/contracts.rs",
            "source-rust/subsystems/interpreter/instructions/terminators/terminators.rs",
            "source-rust/subsystems/compiler/psi/access/cleanup.rs",
            "source-rust/subsystems/compiler/psi/execution/serial_protocol.rs",
            "source-rust/subsystems/compiler/psi-to-native/targets/runtime-abi/src/descriptor_io.rs",
            "source-rust/subsystems/compiler/psi-to-native/representations/target-operations/target-vocabulary/src/calling/boundary/realizations.rs",
            "source-rust/subsystems/interpreter/host/src/execution/host_imports/io/descriptor_io.rs",
            "source-rust/subsystems/interpreter/host/src/execution/host_imports/io/buffered_output.rs",
            "source-rust/subsystems/interpreter/host/src/execution/host_imports/wasm/intrinsics.rs",
            "source-rust/subsystems/interpreter/host/src/execution/host_imports/wasm/mod.rs",
            "source-rust/application/src/execution/cases.rs",
            "source-rust/subsystems/compiler/build/publication/output.rs",
            "source-rust/subsystems/compiler/build/publication/publication.rs",
            "source-rust/subsystems/compiler/psi-to-native/driver/driver.rs",
            "source-rust/subsystems/compiler/psi-to-native/driver/image/components/components.rs",
            "source-rust/subsystems/compiler/psi-to-native/driver/synchronization.rs",
            "source-rust/subsystems/compiler/psi-to-native/verification/provider-admission/admit_providers.rs",
            "source-rust/subsystems/compiler/psi-to-native/wasm/src/emit.rs",
            "source-rust/subsystems/compiler/psi-to-native/wasm/src/lib.rs",
            "source-rust/subsystems/compiler/psi/artifact/codec/lib.rs",
            "source-rust/subsystems/compiler/source-to-psi/representations/checked-program/checked_program.rs",
            "source-rust/subsystems/interpreter/embedding/call_observations.rs",
            "source-rust/subsystems/interpreter/embedding/instance/certified.rs",
            "source-rust/subsystems/interpreter/embedding/instance/component_binding.rs",
            "source-rust/subsystems/interpreter/instructions/execution/execution.rs",
            "source-rust/subsystems/interpreter/embedding/program/execution.rs",
            "source-rust/subsystems/interpreter/host/retained-image/retained_image.rs",
            "source-rust/subsystems/interpreter/interpreter.rs",
            "source/application/commands/build_command.omg",
            "source/application/commands/run.omg",
            "source/application/source_to_native/application_image.omg",
            "source/application/source_to_native/canonical_thirteen_stage.omg",
            "source/application/source_to_native/source_to_native.omg",
            "source/subsystems/compiler/facade/compiler.omg",
            "source/subsystems/compiler/psi/artifact/codec/canonical_publish.omg",
            "source/subsystems/compiler/psi/artifact/codec/closed_module.omg",
            "source/subsystems/compiler/psi/artifact/codec/division_evidence.omg",
            "source/subsystems/compiler/psi/artifact/codec/envelope.omg",
            "source/subsystems/compiler/psi/artifact/codec/inspection_records.omg",
            "source/subsystems/compiler/psi/artifact/codec/module_inspection.omg",
            "source/subsystems/compiler/psi/artifact/wire/module_catalog.omg",
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg",
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/field_projection.omg",
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/storage_types.omg",
            "source/subsystems/compiler/source-to-psi/source_to_psi_envelope.omg",
            "source/subsystems/compiler/psi/artifact/codec/module_psi_report.omg",
            "source/subsystems/compiler/psi/artifact/wire/declaration_foundations/entry_contracts.omg",
            "source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/build.omg",
            "source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/canonical_native_pipeline.omg",
            "source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/canonical_native_pipeline_test.omg",
            "source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/psiart_to_canonical_native.omg",
            "source/subsystems/compiler/psi-to-native/driver/full_native_pipeline/build.omg",
            "source/subsystems/compiler/psi-to-native/driver/full_native_pipeline/full_native_pipeline.omg",
            "source/subsystems/compiler/psi-to-native/driver/full_native_pipeline/full_native_pipeline_test.omg",
            "source/subsystems/compiler/psi-to-native/driver/psi_to_native.omg",
            "source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/build.omg",
            "source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/saved_psi_to_native.omg",
            "source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/saved_psi_to_native_test.omg",
            "source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/saved_psi_wasm.omg",
            "source/subsystems/compiler/psi-to-native/representations/abstract-operations/abstract_operation_program.omg",
            "source/subsystems/compiler/psi-to-native/targets/wasm/atomics_and_memory64.omg",
            "source/subsystems/compiler/psi-to-native/targets/wasm/leb128.omg",
            "source/subsystems/compiler/psi-to-native/targets/wasm/module_codec.omg",
            "source/subsystems/compiler/psi-to-native/targets/wasm/build.omg",
            "source/subsystems/compiler/psi-to-native/targets/wasm/saved_psi_to_wasm.omg",
            "source/subsystems/compiler/psi-to-native/targets/wasm/saved_psi_to_wasm_test.omg",
            "source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/psiart_multifunc_bridge_test.omg",
            "source/subsystems/compiler/psi/artifact/codec/scalar_inspection.omg",
            "source/subsystems/compiler/psi/artifact/wire/build.omg",
            "source/subsystems/compiler/psi/artifact/wire/scalar_machine_body.omg",
            "source/subsystems/compiler/psi/artifact/wire/scalar_machine_body_test.omg",
            "source/subsystems/compiler/psi/artifact/wire/structural_operation_encode.omg",
            "source/subsystems/compiler/psi/artifact/wire/scalar_module_declarations.omg",
            "source/subsystems/compiler/psi/verify/verify.omg",
            "source/foundation/wire/codec_bytes.omg",
            "source/subsystems/compiler/psi/artifact/declaration-encoding/wire.omg",
            "source/subsystems/interpreter/storage.omg",
            "source/subsystems/interpreter/build.omg",
            "source/subsystems/interpreter/engine_test.omg",
            "source/subsystems/interpreter/engine.omg",
        ))
    review_host_files(omega, SOURCE / manifest, expected)
    check = [lean, "-DwarningAsError=true", "--run", "PsiHostedAdmissionCheck.lean"]
    if split or mandatory:
        atomic_policy(lean, env, out, policies, mandatory=mandatory)
    if mandatory:
        digest = [lean, "-DwarningAsError=true", "--run", "PsiSourceDigestCheck.lean"]
        print(verify.run(digest, cwd=SOURCE, env=env).strip(), flush=True)
        review_construction_publication(lean, env, out, omega, policies[2])
        scalar_output(lean, env, omega / "source/subsystems/compiler")
        cursor = root / "interpreter/instructions/execution/cursor.rs"
        select = [lean, "-DwarningAsError=true", "--run", "PsiRustCursorCheck.lean", cursor]
        print(verify.run(select, cwd=SOURCE, env=env).strip(), flush=True)
    if split:
        check.append("--split")
    elif not mandatory:
        check.append("--v62")
    serial_controls(lean, env, out, path, execution / "execution.rs", check,
                    split=split, mandatory=mandatory, hosted=False)


def serial_controls(lean, env, out, path, caller, check, *, split, mandatory, hosted):
    print(verify.run([*check, path, caller], cwd=SOURCE, env=env).strip(), flush=True)
    source = path.read_text()
    altered = out / "changed-serial.rs"
    extra = (
        ("strict_serial || module_requires_serial_admission", "strict_serial && module_requires_serial_admission"),
        ("projection.check().is_err()", "false"),
        ("!projection.matches(closed_module)", "false"),
        ("return Self::prepare(instance, artifact, cohort, adapters);", "return Ok(instance);"),
        ("first_disallowed_ordinary_row(module, root).is_some()", "first_disallowed_ordinary_row(module, root).is_none()"),
        ("report: String::new(),", "report: projection.report(),"),
    ) if split else ()
    if hosted:
        predicate = "is_sealed_storage_run" if "--typed-cli" in check else "is_sealed_byte_run"
        extra += (("if fact != 253", "if false"), ("|| provider.is_some()", "|| false"),
                  ("!instance.uses_local_storage(boundary, adapters.storage())", "false"),
                  (f"TerminalInstance::{predicate}(module, declaration)", "true"),
                  (f"|| TerminalInstance::{predicate}(module, boundary)", "|| true"))
    if mandatory:
        extra += (("(38, 11) => true", "(38, 15) => true"),
                  ("(38, 12) => true", "(38, 252) => true"),
                  ("if fact == 12", "if false"),
                  ("(127, 14) => true", "(122, 14) => true"),
                  ("if (fact == 13) !=", "if (fact == 13) =="),
                  ("exits.push((id.get(), required.get()));", "exits.push((id.get(), id.get()));"),
                  ("exits.next() != Some(&(key.0, required.get()))", "false"),
                  ("fact == 3 && required != boundary_id", "false"),
                  ("exits.next().is_none()", "true"))
    for old, new in (*extra, ("(38, 253) => !live", "(38, 253) => true"),
                     ("(38, 4) => true", "(38, 252) => true"),
                     ("(38, 6) => true", "(38, 7) => true"),
                     ("(111, 10) => true", "(111, 255) => true"),
                     ("self.catalog.iter().filter_map", "self.catalog.iter().take(1).filter_map"),
                     ("required |= live[slot]", "required = live[slot]"),
                     ("!required || live[target]", "true || live[target]"),
                     ("present == self.catalog.is_empty()", "false"),
                     ("(71, 9) => true", "(71, 255) => true"),
                     ("(75, 9) => true", "(76, 9) => true"),
                     ("(38, 8) => true", "(38, 7) => true"),
                     ("(38, 2) => true", "(38, 3) => true"),
                     ("(121, 1) => true", "(121, 255) => true"),
                     ("(38, 253) => !live,\n        _ => false,", "(38, 253) => !live,\n        _ => true,"),
                     ("(true, 3) => target != 0", "(true, 3) => true"),
                     ("(true, 5) => target == 0", "(true, 5) => true"),
                     ("|old| old != value", "|old| false"),
                     ("row.boundary.get(), row.candidate.get()", "row.candidate.get(), row.boundary.get()"),
                     ("if !offers.contains(&(key.0, target))", "if false"),
                     ("body.calls.push(target);", "body.calls.push(1);"),
                     ("if !resolution(key.1, fact, target)", "if false"),
                     ("self.bodies == expected", "true"),
                     ("&& same_catalog", "&& true"),
                     ("if !projection.matches(artifact.closed_module().module())", "if false"),
                     ("closed.semantic_bytes() != artifact.semantic_bytes()", "false"),
                     ("self.instance.invoke(work)", "other.invoke(work)"),
                     ("match (tag, fact)", "match (fact, tag)")):
        count = 2 if split and old in {"report: String::new(),",
                                      "closed.semantic_bytes() != artifact.semantic_bytes()"} else 1
        if source.count(old) != count:
            raise ValueError(f"Missing Rust admission control: {old}")
        for index in range(count):
            # Corrupt one branch at a time, including each fallback exit.
            pieces = source.split(old)
            altered.write_text(old.join(pieces[:index+1]) + new + old.join(pieces[index+1:]))
            message = verify.run([*check, altered, caller], cwd=SOURCE, env=env, expected=(1,))
            if "Unexpected Rust decision syntax" not in message and "Unreviewed Rust" not in message:
                raise RuntimeError(f"Unexpected host table failure: {message}")
    loop = caller.read_text()
    routes = (
        ("serial::Invocation::prepare_hosted(", "serial::Invocation::unchecked("),
        ("ObservationMode::Capture, true)", "ObservationMode::Capture, false)"),
        ("installed_entry.machine,\n        &adapters,", "other,\n        &adapters,"),
        ("&adapters,\n        strict_serial,", "&adapters,\n        false,"),
        ("synchronization_dispatch = invocation.finish()", "synchronization_dispatch = other.finish()"),
    ) if split else (("serial::Invocation::prepare(instance, request.artifact, cohort_entry, &adapters)?",
                      "instance"),)
    for old, new in (*routes,
                     ("host.admit_runtime_supplies(installation.native_code_layouts())? != installation",
                      "false"),
                     (".invoke(&mut work)", ".invoke_unchecked(&mut work)"),
                     ("let first_quantum =", "let _ = raw.invoke(&mut work); let first_quantum ="),
                     ("work.replenish(additional)", "replace_and_replenish(additional)")):
        if loop.count(old) != 1:
            raise ValueError(f"Missing Rust loop control: {old}")
        altered.write_text(loop.replace(old, new))
        message = verify.run([*check, path, altered], cwd=SOURCE, env=env, expected=(1,))
        if "Unexpected Rust invocation" not in message:
            raise RuntimeError(f"Unexpected host invocation failure: {message}")


def typed_launch_controls(lean, env, out, omega):
    print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCliServicesCheck.lean",
                      omega, omega / "source/library"], cwd=SOURCE, env=env).strip(), flush=True)
    interpreter = omega / "source-rust/subsystems/interpreter"
    cursor = interpreter / "instructions/execution/cursor.rs"
    print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiRustCursorCheck.lean", cursor],
                     cwd=SOURCE, env=env).strip(), flush=True)
    host = interpreter / "host/src/execution"
    instance = interpreter / "embedding/instance/instance.rs"
    command = [lean, "-DwarningAsError=true", "--run", "PsiHostedAdmissionCheck.lean", "--typed-cli"]
    serial, caller = host / "serial.rs", host / "execution.rs"
    serial_controls(lean, env, out, serial, caller, [*command, instance],
                    split=False, mandatory=True, hosted=True)
    source = instance.read_text()
    changed = out / "changed-instance.rs"
    guards = ("byte_run_initialize", "zeroed_run_initialize", "byte_run_retire", "run_slice")
    edits = [f"terminal_semantics::{name}_contract(types, boundary).is_ok()" for name in guards]
    edits += ["std::ptr::addr_eq(installed, resolver)",
              "!execution.boundary_supplies.contains_key(&boundary)",
              "!execution.external_bindings.contains_key(&boundary)",
              "!self.program.program.has_provider(&boundary)",
              "self.invoked || self.closed || self.storage_resolver.is_some()"]
    for token in edits:
        if source.count(token) != 1:
            raise ValueError(f"Missing sealed storage guard: {token}")
        changed.write_text(source.replace(token, "false" if token.startswith("self.invoked") else "true"))
        result = verify.run([*command, changed, serial, caller], cwd=SOURCE, env=env, expected=(1,))
        if "Unreviewed Rust sealed storage resolver" not in result:
            raise RuntimeError(f"Unexpected storage review failure: {result}")
    print(f"cli-launch resolver-changes-rejected={len(edits)}", flush=True)


def cli_runtime_controls(lean, env, out, omega, *, typed=False):
    root = omega / "source-rust/subsystems"
    interpreter = root / "interpreter"
    execution = interpreter / "host/src/execution"
    policies = (
        root / "compiler/foundation/language-core/src/atomic/atomic.rs",
        root / "compiler/psi/artifact/wire/src/codecs/block_wire/atomic_operations.rs",
        omega / "source/subsystems/compiler/psi/artifact/wire/codecs/sections/structure/machine_body_catalog.omg",
        root / "compiler/psi/artifact/codec/synchronization.rs",
        interpreter / "instructions/execution/atomic_operations.rs",
        interpreter / "memory/primitives/component_scalar_loans.rs",
        root / "compiler/psi/artifact/codec/synchronization/interrupts.rs",
        interpreter / "embedding/program/execution.rs",
    )
    atomic_policy(lean, env, out, policies, mandatory=True, hosted=True, typed=typed)
    run = [lean, "-DwarningAsError=true", "--run"]
    if typed:
        typed_launch_controls(lean, env, out, omega)
    else:
        serial_controls(lean, env, out, execution / "serial.rs", execution / "execution.rs",
                        [*run, "PsiHostedAdmissionCheck.lean", "--hosted-cli"],
                        split=False, mandatory=True, hosted=True)
        cursor = interpreter / "instructions/execution/cursor.rs"
        print(verify.run([*run, "PsiRustCursorCheck.lean", cursor], cwd=SOURCE, env=env).strip(), flush=True)
    for command in (["PsiSourceDigestCheck.lean"],
                    ["PsiSelfPublicationCheck.lean", "--receiver", omega]):
        print(verify.run([*run, *command], cwd=SOURCE, env=env).strip(), flush=True)


def self_projection(lean, env, out, omega):
    classifier = omega / "source/subsystems/compiler/psi/sync-executable/report.omg"
    publisher = omega / "source/subsystems/interpreter/psi_wire_eval.omg"
    check = [lean, "-DwarningAsError=true", "--run", "PsiSelfProjectionCheck.lean"]
    evaluator = publisher.with_name("psi_wire_exec.omg")
    print(verify.run([*check, "--constants", omega / "source/subsystems"],
                     cwd=SOURCE, env=env).strip(), flush=True)
    print(verify.run([*check, classifier, publisher, evaluator], cwd=SOURCE, env=env).strip(), flush=True)
    changed = out / "changed-exec.omg"
    for arm in ("126 -> false,", "126 -> do_set(st, f, dst, imm),", "126 -> true, 126 -> false,"):
        changed.write_text(evaluator.read_text().replace("126 -> true,", arm))
        error = verify.run([*check, classifier, publisher, changed], cwd=SOURCE, env=env, expected=(1,))
        if "Unexpected saved observation evaluator" not in error:
            raise RuntimeError(f"Unexpected observation failure: {error}")
    altered = out / "changed-report.omg"
    source = classifier.read_text()
    for old, new in (("op == 58 -> 38", "op == 58 -> 0"),
                     ("op == 13 -> 38", "op == 13 -> 0"),
                     ("op == 33 || op == 34", "op == 34"),
                     ("op == 33 || op == 34", "op == 33"),
                     ("op >= 170 && op <= 176", "op >= 170 && op <= 175"),
                     ("op == 188 -> 170", "op == 188 -> 0"),
                     ("17 -> 38", "17 -> 0"), ("6 -> 74", "6 -> 0"),
                     ("(imm >> 8) & 15", "(imm >> 8) & 7"),
                     ("(imm >> 8) & 255", "(imm >> 8) & 15"),
                     ("0 -> 121", "0 -> 124"), ("2 -> 123", "3 -> 123"),
                     ("imm < 256", "imm < 512"),
                     ("tag == 148", "tag == 149"),
                     ("tag == 135", "tag == 147"),
                     ("_ -> 255", "_ -> 0")):
        if old not in source:
            raise ValueError(f"Missing classifier control: {old}")
        altered.write_text(source.replace(old, new, 1))
        message = verify.run([*check, altered, publisher, evaluator], cwd=SOURCE, env=env, expected=(1,))
        if "Unexpected classifier syntax" not in message and "Classifier disagrees" not in message:
            raise RuntimeError(f"Unexpected classifier failure: {message}")

    source = publisher.read_text()
    for old, new in (("preserves_synchronization(ir, m, base) -> true", "true -> true"),
                     ("!service_spans(ir)", "false"),
                     ("b == 0 -> found", "b == 0 -> true"),
                     ("count && found -> false","count && found -> true"),
                     ("count > ir.inst_count - start + 1", "false"),
                     ("i - start < count ->", "i - start <= count ->"),
                     ("service_link(prog, ir, m, bslot, idx, previous) -> true", "true -> true"),
                     ("slot == requirement", "true"),
                     ("m.op_build_request[j] != 0", "false"),
                     ("m.op_native_provider_import[j] != 0", "false"),
                     ("m.op_native_provider_import[oslot] = 0", "m.op_native_provider_import[oslot] = 1"),
                     ("m.blk_term_arg0[block] == inst.arg0", "true"),
                     ("inst.arg1 == m.op_arg1[j] && io_selector(", "inst.arg1 == m.op_arg1[j] || io_selector("),
                     ("selector | 65536u64", "selector | 131072u64"),
                     ("off + 2 == cnt", "true"),
                     ("ir.insts[idx + 1].op == |psi|::OP_UNREACHABLE", "true"),
                     ("(ir.inst_flags[idx + 1] & |psi|::INST_ERASED) == 0", "true"),
                     ("|psi|::OP_IO_CALL -> fail_m(m, |pw_cod|::PSI_ERR_UNCHECKED)", "|psi|::OP_IO_CALL -> true"),
                     ("&& susp == 0 {", "&& susp <= 1 {"),
                     ("lo.val, sk.val, susp.val)", "lo.val, sk.val, 0)"),
                     ("let base: u64 = m.op_count", "let base: u64 = 0"),
                     ("i == 0 && j == base", "i == 0 || j == base"),
                     ("i == 0 || j == base || source != saved -> false", "source != saved -> true"),
                     ("inst.arg0 != m.op_arg0[j]", "false"),
                     ("|psi|::OP_CALL -> 13,", "|psi|::OP_CALL -> 0,"),
                     ("|pw_cod|::P_OP_CALL_UNIT -> 13,", "|pw_cod|::P_OP_CALL_UNIT -> 0,"),
                     ("|pw_cod|::P_OP_BOUND_CALL -> 255,", "|pw_cod|::P_OP_BOUND_CALL -> 13,"),
                     ("(inst.dst > 0) !=", "(inst.dst > 0) =="),
                     ("ir.call_args[a] != m.call_args[b]", "false"),
                     ("b + 1, count - 1", "b, count - 1"),
                     ("!payload(source, inst.imm, m.op_imm[j])", "false"),
                     ("ir.call_args[a + 1] == m.call_args[b + 1]", "true"),
                     ("((wire >> 8) & 15) != 5", "false"),
                     ("((wire >> 12) & 15)", "((wire >> 8) & 15)"),
                     ("(ir.inst_flags[i] & |psi|::INST_ERASED) != 0 -> false", "false -> false"),
                     ("compare(ir, m, base, i - 1, j - 1)", "true")):
        if source.count(old) != 1:
            raise ValueError(f"Review the ordinary Psi publisher control: {old}")
        altered.write_text(source.replace(old, new))
        message = verify.run([*check, classifier, altered, evaluator], cwd=SOURCE, env=env, expected=(1,))
        if "Unexpected Psi publication gate" not in message:
            raise RuntimeError(f"Unexpected Psi publication control failure: {message}")
    print("Rejected 36 changes to self-host publication and decoding.", flush=True)


def control_checks(entry, env, out):
    # Synthetic control cannot authorize an executable with or without exits.
    report, dispatch, code, vm, image = (out / f"control.{suffix}" for suffix in
                                        ("rows", "dispatch", "sites", "vm", "image"))
    image.write_bytes(b"control parser fixture")
    report.write_text("psisync-v6.1 report rows=10 obligations=2 first_row=4 first_tag=38 "
                      "layout=1:0:2,2:6,3:8 slots=7:0,8:1 offers=7:3,7:2 exits=8:8 map=00000026002600000000")
    dispatch.write_text("psisync-v6.4 dispatch entry=1 graph=1:0:2:3,2:6,3:8 "
                        "bindings=7:0:2:3,8:1:5:0 exits=8:8 pairs=0000000000002602000026050000000000000000")
    source = "psi control-v1 1:5:0/5,c:2,l,q:2:6:3:7/6,b:7,u/7,x:8;2:1:0/1,l,r;3:1:0/1,l,u"
    lowered = "psi vm-v1 1:5/c:1,l,q:2:6:1:3:7:2/g,u/g;2:1/l,r;3:1/l,u"
    code.write_text(source)
    vm.write_text(lowered)
    check = [*entry, "--control", code, vm, report]
    command = [*check, dispatch, "1", image, image]
    # An arbitrary nonempty byte string cannot back a process exit.
    verify.run(command, cwd=SOURCE, env=env, expected=(1,))
    # Replace the exit by a second ordinary call. Its graph agrees, but
    # the image has no decodable boundary table.
    report.write_text("psisync-v6.1 report rows=11 obligations=2 first_row=4 first_tag=38 "
                      "layout=1:0:2,2:7,3:9 slots=7:0,8:0 offers=7:3,7:2 map=0000002600260000000000")
    dispatch.write_text("psisync-v6.4 dispatch entry=1 graph=1:0:2:3,2:7,3:9 "
                        "bindings=7:0:2:3,8:0:4:0 pairs=00000000000026020000260400000000000000000000")
    source = source.replace("/7,x:8", "/7,b:8,u")
    lowered = lowered.replace("/g;", "/g,u;")
    code.write_text(source)
    vm.write_text(lowered)
    verify.run(command, cwd=SOURCE, env=env, expected=(1,))
    verify.run(command[:-3], cwd=SOURCE, env=env, expected=(1,))
    # The positive parser and provider controls operate on typed graphs.
    # No synthetic image may receive an executable control result.
    verify.run([entry[0], "-DwarningAsError=true", "PsiControlExamples.lean"],
               cwd=SOURCE, env=env)


def dispatch_controls(entry, env, out):
    report = out / "dispatch-report"
    pairs = out / "dispatch-pairs"
    report.write_text("psisync-v6.1 report rows=6 obligations=5 first_row=2 first_tag=121 "
                      "layout=1:0,2:3 slots=7:0,8:1,9:0,10:1 offers=7:2,8:1 exits=8:8,10:8 map=007926262626")
    good = ("psisync-v6.4 dispatch entry=1 graph=1:0:2,2:3:1 "
            "bindings=7:0:2:2,8:1:3:1,9:0:4:0,10:1:5:0 exits=8:8,10:8 pairs=000079012602260326042605")
    pairs.write_bytes(b"")
    verify.run([*entry, report, pairs], cwd=SOURCE, env=env, expected=(1,))
    pairs.write_text(good)
    if verify.run([*entry, report, pairs], cwd=SOURCE, env=env).strip() != "serial-projection rows=6":
        raise RuntimeError("Serial dispatch rejected supported rows")
    legacy = [*entry, "--v62", report, pairs]
    verify.run(legacy, cwd=SOURCE, env=env, expected=(1,))
    pairs.write_text(good.replace("v6.4", "v6.2"))
    verify.run(legacy, cwd=SOURCE, env=env)
    # Local facts require a v6.4 installation, the exact binding and no provider target.
    for fact in (11, 12, 13):
        binding = f"9:0:{fact}:0"
        local = good.replace("9:0:4:0", binding).replace("2604", f"26{fact:02x}")
        pairs.write_text(local)
        verify.run([*entry, report, pairs], cwd=SOURCE, env=env)
        pairs.write_text(local.replace("v6.4", "v6.2"))
        verify.run(legacy, cwd=SOURCE, env=env, expected=(1,))
        for invalid in (local.replace("v6.4", "v6.2"), local.replace(binding, f"9:0:{fact}:1"),
                        local.replace(binding, "9:0:4:0")):
            pairs.write_text(invalid)
            verify.run([*entry, report, pairs], cwd=SOURCE, env=env, expected=(1,))
    pairs.write_text(good)
    ordinary_report = report.read_text()
    report.write_text(ordinary_report.replace("first_tag=121", "first_tag=127").replace("map=0079", "map=007f"))
    transfer = good.replace("00007901", "00007f0e")
    pairs.write_text(transfer)
    verify.run([*entry, report, pairs], cwd=SOURCE, env=env)
    for invalid in (transfer.replace("7f0e", "7f01"), transfer.replace("v6.4", "v6.3")):
        pairs.write_text(invalid)
        verify.run([*entry, report, pairs], cwd=SOURCE, env=env, expected=(1,))
    report.write_text(ordinary_report)
    pairs.write_text(good)
    # The graph and tags still validate if we swap roots or images.
    # Exact invocation replay must additionally reject each substitution.
    requested, retained = out / "requested", out / "installed"
    replay = [*entry, report, pairs, "1", requested, retained]
    requested.write_bytes(b"")
    retained.write_bytes(b"")
    if "Missing executable" not in verify.run(replay, cwd=SOURCE, env=env, expected=(1,)):
        raise RuntimeError("Matching empty files must not establish executable identity")
    requested.write_bytes(b"first")
    retained.write_bytes(b"first")
    if verify.run(replay, cwd=SOURCE, env=env).strip() != "serial-installation rows=6":
        raise RuntimeError("Failed exact replay")
    for root, image in (("2", b"first"), ("1", b"other")):
        retained.write_bytes(image)
        message = verify.run([*entry, report, pairs, root, requested, retained],
                             cwd=SOURCE, env=env, expected=(1,))
        if "Unsupported or mismatched dispatch" not in message:
            raise RuntimeError("Expected rejection of a substituted invocation")
    ordinary = report.read_text()
    retained.write_bytes(b"first")
    # A coordinated change to a local binding and the corresponding
    # graph edge still names a live machine. Require a published offer.
    for bad in (ordinary.replace(" offers=7:2,8:1", ""), ordinary.replace("7:2,8:1", "7:1,8:2"),
                ordinary.replace("7:2,8:1", "7:2"), ordinary.replace("7:2,8:1", "7:2,8:0")):
        report.write_text(bad)
        verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
    report.write_text(ordinary)
    pairs.write_text(good.replace("1:0:2,", "1:0:1,").replace("7:0:2:2", "7:0:2:1"))
    verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
    # More than one valid candidate may implement the same requirement.
    report.write_text(ordinary.replace("7:2,8:1", "7:1,7:2,8:1"))
    verify.run(replay, cwd=SOURCE, env=env)
    reference = out / "first.dispatch"
    reference.write_text(good)
    pair = [*replay, reference, retained]
    # Both graph and provider were changed consistently. These two valid
    # installations must fail the stronger paired replay.
    reason = verify.run(pair, cwd=SOURCE, env=env, expected=(1,))
    if "Different installed provider graph" not in reason:
        raise RuntimeError(f"Unexpected paired rejection: {reason}")
    pairs.write_text(good.replace("7:0:2:2,8:1:3:1", "8:1:3:1,7:0:2:2"))
    if verify.run(pair, cwd=SOURCE, env=env).strip() != "serial-pair rows=6":
        raise RuntimeError("Equivalent provider tables should compare equal")
    other_image = out / "stale-second"
    other_image.write_bytes(b"stale")
    verify.run([*replay, reference, other_image], cwd=SOURCE, env=env, expected=(1,))
    # Both candidates are offered. Changing just the resolution while
    # retaining the installed graph still fails, as does changing a host
    # origin without changing the installed fact.
    for changed in (good.replace("7:0:2:2", "7:0:2:1"), good.replace("9:0:4:0", "9:0:6:0")):
        pairs.write_text(changed)
        verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
    # Bind the direct prefix separately from the local-provider suffix.
    direct = ordinary.replace("layout=1:0,", "layout=1:0:1,")
    report.write_text(direct)
    pairs.write_text(good.replace("1:0:2,", "1:0:1:2,"))
    verify.run(replay, cwd=SOURCE, env=env)
    for bad in (good, good.replace("1:0:2,", "1:0:2:1,"), good.replace("1:0:2,", "1:0:1:1,")):
        pairs.write_text(bad)
        verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
    pairs.write_text(good)
    for bad in (ordinary.replace("layout=1:0,2:3 ", ""), ordinary.replace("2:3 ", "2:2 "),
                ordinary.replace("7:0,", "7:1,"), ordinary.replace("8:1,", "8:0,"),
                ordinary.replace("9:0,", ""), ordinary.replace("10:1 ", "10:1,7:0 ")):
        report.write_text(bad)
        verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
    report.write_text(ordinary)
    for bad in ("7:0:2:1", "7:0:2:0", "7:0:2:2,7:0:2:2", "7:0:2:2,99:0:4:0",
                "7:1:2:2", "0:0:2:2", "7:0:3:2"):
        pairs.write_text(good.replace("7:0:2:2", bad))
        verify.run(replay, cwd=SOURCE, env=env, expected=(1,))
    pairs.write_text(good.replace("2604", "2606").replace("9:0:4:0", "9:0:6:0"))
    verify.run([*entry, report, pairs], cwd=SOURCE, env=env)
    # The last row is an unbound import. Its caller is outside the closed set.
    dormant = good.replace("1:0:2,2:3:1", "1:0:2,2:3:1,3:5").replace("2605", "26fd")
    isolated = ordinary.replace("2:3 slots", "2:3,3:5 slots").replace("10:1 offers", "10:0 offers")
    isolated = isolated.replace(" exits=8:8,10:8", " exits=8:8")
    report.write_text(isolated)
    dormant = dormant.replace("10:1:5:0", "10:0:253:0").replace(" exits=8:8,10:8", " exits=8:8")
    pairs.write_text(dormant)
    verify.run([*entry, report, pairs], cwd=SOURCE, env=env)
    # The caller's only direct edge is a loop. Reaching body 2 requires a
    # descriptor. Body 3 must stay outside the entire closure.
    tagged = isolated.replace("007926", "006f26").replace("tag=121", "tag=111")
    tagged = tagged.replace("7:2,8:1", "7:1,8:1")
    indirect = dormant.replace("7901", "6f0a").replace("1:0:2", "1:0:1").replace("7:0:2:2", "7:0:2:1")

    def catalog_case(published, installed, graph=indirect, *, success=False):
        report.write_text(tagged.replace(" map=", f"{published} map="))
        pairs.write_text(graph.replace(" pairs=", f"{installed} pairs="))
        message = verify.run([*entry, report, pairs], cwd=SOURCE, env=env, expected=(0,) if success else (1,))
        if not success and "Unsupported or mismatched dispatch" not in message:
            raise RuntimeError(f"Unexpected catalog failure: {message}")

    table = " catalog=2,1,2"
    catalog_case(table, table, success=True)
    for bad in ("", " catalog=", " catalog=0", " catalog=2,9", " catalog=01", " catalog=2,3"):
        catalog_case(bad, bad)
    for changed in ("", " catalog=1,2,2", " catalog=2,1", " catalog=1"):
        catalog_case(table, changed)
        catalog_case(changed, table)
    for bad in (indirect.replace("6f0a", "6fff"), indirect.replace("1:0:1", "1:0"),
                indirect.replace("2:3:1", "2:3:1:3")):
        catalog_case(table, table, bad)
    # A correctly recorded edge from a descriptor into the dormant body
    # must be refused by closure, even with exact graph correspondence.
    report.write_text(tagged.replace("2:3,3:5", "2:3:3,3:5").replace(" map=", f"{table} map="))
    pairs.write_text(indirect.replace("2:3:1", "2:3:3:1").replace(" pairs=", f"{table} pairs="))
    verify.run([*entry, report, pairs], cwd=SOURCE, env=env, expected=(1,))
    report.write_text(ordinary)
    for bad in ("", good[:-1], good[:-2], good[:-4], good + "0000", good + "\n" + good,
                dormant.replace("2:3:1", "2:3:1:3"), dormant.replace("entry=1", "entry=3"),
                dormant.replace("26fd", "26ff"), dormant.replace("26fd", "26fc"),
                good.replace("1:0:2", "1:0"), good.replace("1:0:2", "1:1:2"), good.replace("1:0:2", "1:0:4"),
                good.replace("2:3:1", "1:3:1"), good.replace("2:3:1", "2:0:1"),
                good.replace("7901", "79ff"), good.replace("7901", "2604"),
                good.replace("2604", "2600"), good.replace("2602", "26fc"),
                good.replace("2604", "2607"), good.replace("2604", "2601"),
                good.replace("2602", "26fd"), good.replace("2602", "26fe"),
                good.replace("2602", "26ff"), good.replace("2603", "4703")):
        pairs.write_text(bad)
        message = verify.run([*entry, report, pairs], cwd=SOURCE, env=env, expected=(1,))
        if "Unsupported or mismatched dispatch" not in message and "Expected one projection" not in message:
            raise RuntimeError(f"Unexpected dispatch failure: {message}")


def typed_local_projection(binary, entry, env, out, omega):
    """Each typed local operation must keep its tag and origin on both ordinary paths."""
    for label, name, expected, fact in (
            ("callable", "callable_formation_contract/positive", {111}, 10),
            ("field", "bound_callable_field_projection/valid", {111}, 10),
            ("swap", "atomic_param_swap_and_bool/positive", {71, 72, 73, 74}, 9),
            ("once", "atomic_compare_exchange_once", {71, 72, 74}, 9),
            ("fetch", "atomic_bounded_fetch/local", {71, 72, 75}, 9)):
        main = omega / "samples/spec/language" / name / "main.omg"
        image, report = out / f"{label}.psi", out / f"{label}.txt"
        verify.run([binary, "--emit-psi", image, "--report-file", report, main], cwd=omega)
        published = projection(report.read_text())
        report.write_text(published + "\n")
        tags = bytes.fromhex(published.partition(" map=")[2])
        if set(tags) - {0} != expected:
            raise RuntimeError(f"Unexpected local inventory in {name}")
        for mode, program in (("source", main), ("saved", image)):
            scratch = out / f"{label}-{mode}"
            scratch.mkdir()
            run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
            verify.run([binary, "run", "--keep", program], cwd=omega, env=run_env)
            [dispatch] = scratch.glob("*/psi.dispatch")
            retained = dispatch.with_name("program.oterm")
            inspection = verify.run([binary, "psi", "inspect", "--artifact", retained], cwd=omega)
            pairs = bytes.fromhex(dispatch.read_text().split(" pairs=")[1])
            if (projection(inspection) != published or pairs[::2] != tags or
                    pairs[1::2] != bytes(fact if t else 0 for t in tags)):
                raise RuntimeError(f"Unexpected {mode} local installation for {name}")
            verify.run([*entry, report, dispatch, machine_entry(inspection), image, retained],
                       cwd=SOURCE, env=env)
            verify.run([binary, "run", program], cwd=omega, env=run_env)
    print("Checked direct and saved catalog calls and local atomics, including both exchange forms.", flush=True)


def numeric_projection(binary, entry, env, out, omega):
    """Require actual bound arithmetic and independently replay the retained installation."""
    import subprocess

    scratch = out / "sensor"
    scratch.mkdir()
    run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
    build = "samples/programs/arithmetic/sensor_min_max/build.omg"
    run = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64", build],
                         cwd=omega, env=run_env, stdin=subprocess.DEVNULL, capture_output=True,
                         timeout=180)
    if run.returncode != 33:
        raise RuntimeError(f"Unexpected sensor result ({run.returncode}): {run.stderr[:512]!r}")
    [dispatch] = scratch.glob("*/psi.dispatch")
    pairs = bytes.fromhex(dispatch.read_text().split(" pairs=")[1])
    numbers = sum(row == (38, 6) for row in zip(pairs[::2], pairs[1::2], strict=True))
    if not numbers:
        raise RuntimeError("No actual numeric adapter in the installed program")
    retained = dispatch.with_name("program.oterm")
    image, report = scratch / "sensor.psi", scratch / "sensor.row"
    verify.run([binary, "build", "--emit-psi", image, "--target", "linux_x86_64", build],
               cwd=omega, env=run_env)
    inspection = verify.run([binary, "psi", "inspect", "--artifact", image], cwd=omega)
    report.write_text(projection(inspection) + "\n")
    verify.run([*entry, report, dispatch, machine_entry(inspection), image, retained],
               cwd=SOURCE, env=env)
    print(f"Checked {numbers} installed arithmetic sites and sensor result 33.", flush=True)


def timer_projection(binary, entry, env, out, omega):
    """Inspect a real timer installation without depending on elapsed wall time."""
    import subprocess

    scratch = out / "timer"
    scratch.mkdir()
    guest = scratch / "empty"
    guest.mkdir()
    run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
    build = "samples/programs/algorithms/binary_search_viz/build.omg"
    run = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64",
                          "--run-directories-readonly", f"{guest}::/", "--psi-work-budget", "1",
                          build], stdin=subprocess.DEVNULL, cwd=omega, env=run_env,
                         capture_output=True, timeout=240)
    if run.returncode < 0 or b"admission refused" in run.stderr:
        raise RuntimeError(f"Timer installation failed: {run.stderr[:512]!r}")
    [dispatch] = scratch.glob("*/psi.dispatch")
    pairs = bytes.fromhex(dispatch.read_text().split(" pairs=")[1])
    timers = sum(row == (38, 8) for row in zip(pairs[::2], pairs[1::2], strict=True))
    if not timers:
        raise RuntimeError("No bound timer in the checked image")
    retained = dispatch.with_name("program.oterm")
    image, report = scratch / "timer.psi", scratch / "timer.row"
    verify.run([binary, "build", "--emit-psi", image, "--target", "linux_x86_64", build],
               cwd=omega, env=run_env)
    inspection = verify.run([binary, "psi", "inspect", "--artifact", image], cwd=omega)
    report.write_text(projection(inspection) + "\n")
    verify.run([*entry, report, dispatch, machine_entry(inspection), image, retained],
               cwd=SOURCE, env=env)
    # This application binds both the finite poll and a clock read.
    # The poll must not confer its permission on another clock slot.
    negative = out / "clock-read"
    negative.mkdir()
    test_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(negative))}
    blocked = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64",
                              "--run-directories-readonly", f"{guest}::/", "--psi-work-budget", "1",
                              "samples/programs/systems/elapsed_timer/build.omg"],
                             stdin=subprocess.DEVNULL, cwd=omega, env=test_env,
                             capture_output=True, timeout=240)
    if (blocked.returncode != 200 or b"tag 38, fact 252" not in blocked.stderr or
            any(negative.glob("*/psi.dispatch"))):
        raise RuntimeError("Unreviewed clock read escaped timer admission")
    print(f"Checked {timers} installed timer sites and the independent publication.", flush=True)


def runner_projection(binary, entry, env, out, omega):
    """Exercise the actual application and re-read exactly the retained program."""
    import subprocess

    scratch = out / "runner"
    scratch.mkdir()
    run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
    build = "source/application/psi-sync-runner/build.omg"
    # The input exercises the decoder. Neither input nor output goes to the checker.
    sample = b"\0" + (SOURCE / "examples/saved.psiterm").read_bytes()
    result = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64", build],
                            cwd=omega, env=run_env, input=sample, capture_output=True, timeout=600)
    if result.returncode != 0:
        raise RuntimeError(f"Runner failed ({result.returncode}): {result.stderr[:1024]!r}")
    [dispatch] = scratch.glob("*/psi.dispatch")
    expected = b"PSISYNC\x01\x01\x05\xaa\x01\xab\x01\xac\x02\xad\x02\x06\0"
    if dispatch.with_name("terminal.stdout").read_bytes() != expected:
        raise RuntimeError("Runner did not return the expected decoder projection")
    retained = dispatch.with_name("program.oterm")
    published, fresh = out / "runner.psi", out / "runner.txt"
    verify.run([binary, "build", "--emit-psi", published, "--report-file", fresh,
                "--target", "linux_x86_64", build], cwd=omega, env=run_env)
    if published.read_bytes() != retained.read_bytes():
        raise RuntimeError("Independent publication differs from the retained runner")
    inspection = verify.run([binary, "psi", "inspect", "--artifact", retained], cwd=omega)
    root = machine_entry(inspection)
    inspected = projection(inspection)
    if inspected != projection(fresh.read_text()):
        raise RuntimeError("Runner publication and reload projections differ")
    report = out / "runner.row"
    report.write_text(inspected + "\n")
    status = verify.run([*entry, report, dispatch, root, published, retained],
                        cwd=SOURCE, env=env).strip()
    if not status.startswith("serial-installation rows="):
        raise RuntimeError(f"Runner installation did not pass the serial checker: {status}")
    # A second ordinary compilation stops at its first budget boundary.
    # No test input or output should determine the installed bindings.
    short = out / "runner-sliced"
    short.mkdir()
    short_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(short))}
    sliced = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64",
                             "--psi-work-budget", "1", build], cwd=omega, env=short_env,
                            stdin=subprocess.DEVNULL, capture_output=True, timeout=600)
    [early] = short.glob("*/psi.dispatch")
    if (sliced.returncode < 0 or early.read_bytes() != dispatch.read_bytes() or
            early.with_name("program.oterm").read_bytes() != published.read_bytes()):
        raise RuntimeError("A new budget or different input changed the runner installation")

    # Exercise a substitution on this application, independently of its
    # result. Preserve all body offsets, fact bytes and provider counts.
    fields = dispatch.read_text().split(" bindings=")
    if len(fields) != 2:
        raise RuntimeError("Missing installed runner bindings")
    bindings, _, rest = fields[1].partition(" ")
    entries = bindings.split(",")
    slot, kind, fact, target = entries[0].split(":")
    entries[0] = ":".join((slot, str(1 - int(kind)), fact, target))
    altered = out / "runner-altered"
    altered.write_text(fields[0] + " bindings=" + ",".join(entries) + " " + rest)
    message = verify.run([*entry, report, altered, root, published, retained],
                         cwd=SOURCE, env=env, expected=(1,))
    if "Unsupported or mismatched dispatch" not in message:
        raise RuntimeError(f"Unexpected runner binding failure: {message}")
    # Keep the entire installed graph intact. Independently withdraw
    # each selected local implementation from the publication in turn.
    choices = dict(field.split("=", 1) for field in inspected.split() if "=" in field)
    offers = choices["offers"].split(",")
    local = set()
    for record in bindings.split(","):
        key, _, _, target = record.split(":")
        if target != "0":
            local.add(f"{key}:{target}")
    if not local or not local.issubset(offers):
        raise RuntimeError("Runner local bindings lack published candidates")
    changed = out / "runner-withdrawn.row"
    for selected in sorted(local):
        remaining = ",".join(item for item in offers if item != selected)
        field = f" offers={remaining}" if remaining else ""
        changed.write_text(inspected.replace(" offers=" + choices["offers"], field) + "\n")
        message = verify.run([*entry, changed, dispatch, root, published, retained],
                             cwd=SOURCE, env=env, expected=(1,))
        if "Unsupported or mismatched dispatch" not in message:
            raise RuntimeError(f"Unexpected runner candidate failure: {message}")
    print(f"Runner passed mandatory admission and independent replay ({status}, "
          f"{len(entries)} bindings). Altered binding and {len(local)} candidate "
          "withdrawals refused.", flush=True)

    # The build may have selected providers that a bare image cannot resolve.
    # Never reuse the direct installation as a witness for a saved launch.
    saved = out / "runner-saved"
    saved.mkdir()
    saved_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(saved))}
    replay = subprocess.run([binary, "run", "--keep", "--target", "linux_x86_64", published],
                            cwd=omega, env=saved_env, input=sample, capture_output=True, timeout=120)
    bindings = list(saved.glob("*/psi.dispatch"))
    if replay.returncode == 200 and b"has no provider on target" in replay.stderr:
        if bindings or replay.stdout or list(saved.glob("*/terminal.stdout")):
            raise RuntimeError("Saved runner emitted execution data despite missing providers")
        print("Saved runner refused before installation due to missing providers.", flush=True)
        return
    if replay.returncode != 0 or len(bindings) != 1:
        raise RuntimeError(f"Saved runner failed ({replay.returncode}): {replay.stderr[:1024]!r}")
    [installed] = bindings
    if (installed.with_name("program.oterm").read_bytes() != published.read_bytes() or
            installed.with_name("terminal.stdout").read_bytes() != expected):
        raise RuntimeError("Saved runner changed the published image or decoder response")
    verify.run([*entry, report, installed, root, published, installed.with_name("program.oterm")],
               cwd=SOURCE, env=env)
    print("Saved runner independently passed the serial projection check.", flush=True)


def ordinary_reports(binary, entry, env, out, omega):
    """Exercise the actual compiler, decode its saved bytes and check both projections in Lean."""
    src = omega / "samples/spec/language/atomic_boolean_store/main.omg"
    saved = out / "published.psi"
    report = out / "ordinary.txt"
    verify.run([binary, "--emit-psi", saved, "--report-file", report, src], cwd=omega)

    def inspect(path):
        return projection(verify.run([binary, "psi", "inspect", "--artifact", path], cwd=omega))

    fresh = projection(report.read_text())
    reopened = inspect(saved)
    if fresh != reopened:
        raise RuntimeError("Ordinary Psi changed synchronization projection across publication")
    effects = [tag for tag in bytes.fromhex(fresh.partition(" map=")[2]) if tag]
    if sorted(effects) != [71, 72, 76]:
        raise RuntimeError(f"Review emitted Boolean effects: {effects}")
    pure = omega / "samples/spec/build/program_launch_grant/valid/main.omg"
    pure_image = out / "pure.psi"
    pure_report = out / "pure.txt"
    verify.run([binary, "--emit-psi", pure_image, "--report-file", pure_report, pure], cwd=omega)
    pure_rows = projection(pure_report.read_text())
    if pure_rows != inspect(pure_image):
        raise RuntimeError("Ordinary Psi changed the pure projection across publication")
    cases = omega / "tests/fixtures/providers/pass/source_provider_choices"
    paths = sorted(cases.glob("*.psi"))
    if len(paths) != 6:
        raise RuntimeError("Review the saved provider inventory")
    rows = out / "published.rows"
    rows.write_text("\n".join([pure_rows, fresh, reopened, *(inspect(p) for p in paths)]) + "\n")
    groups = verify.run([*entry, rows], cwd=SOURCE, env=env).splitlines()
    expected = ["no-projected-effects"] + [f"obligation-{effects[0]}"] * 2 + [
        "no-projected-effects" if p.name in {"unreached_default.psi", "unreached_helper.psi"}
        else "obligation-38" for p in paths]
    if groups != expected:
        raise RuntimeError(f"Ordinary projection mismatch: {groups}")
    # The CLI has no certification mode. A retained run and a streaming
    # run both enter through the same standalone admission boundary.
    for index, program in enumerate((pure, pure_image)):
        scratch = out / f"run-{index}"
        scratch.mkdir()
        run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
        verify.run([binary, "run", "--keep", program], cwd=omega, env=run_env)
        [dispatch] = scratch.glob("*/psi.dispatch")
        retained = dispatch.with_name("program.oterm")
        inspection = verify.run([binary, "psi", "inspect", "--artifact", retained], cwd=omega)
        if retained.read_bytes() != pure_image.read_bytes() or projection(inspection) != pure_rows:
            raise RuntimeError("Neutral program changed across standalone admission")
        rows.write_text(pure_rows + "\n")
        verify.run([*entry, rows, dispatch, machine_entry(inspection), pure_image, retained],
                   cwd=SOURCE, env=env)
        verify.run([binary, "run", program], cwd=omega, env=run_env)

    refusal = "Psi synchronization admission refused"
    for index, program in enumerate((src, saved)):
        scratch = out / f"refuse-{index}"
        scratch.mkdir()
        run_env = {**env, **dict.fromkeys(("TMPDIR", "TEMP", "TMP"), str(scratch))}
        for flags in ([], ["--keep"]):
            reason = verify.run([binary, "run", *flags, program], cwd=omega, env=run_env,
                                expected=(200,))
            if (refusal not in reason or f", tag {effects[0]}, fact 255" not in reason
                    or any(scratch.glob("*/psi.dispatch"))
                    or any(scratch.glob("*/terminal.stdout"))):
                raise RuntimeError(f"Expected pre-invocation refusal of fence input: {reason}")
    cases = out / "case-inputs"
    cases.mkdir()
    for name in ["first", "second"]:
        (cases / (name + ".stdin")).write_bytes(b"")
    for index, program in enumerate((src, saved)):
        outputs = out / f"refused-cases-{index}"
        verify.run([binary, "run", "--inputs", cases, "--outputs", outputs, program],
                   cwd=omega, env=env, expected=(200,))
        results = (outputs / "results.tsv").read_text().splitlines()
        if (len(results) != 3 or any(refusal not in row for row in results[1:])
                or any(outputs.glob("*.stdout"))):
            raise RuntimeError(f"Unexpected case-mode admission results: {results}")
    print("Standalone source and saved admission passed, including fence refusal.", flush=True)
    print("V6.1 ordinary publication, reloading and six provider projections passed.", flush=True)


def target_controls(lean, env, out, omega):
    """The old protocol scan and the target scan have independent inclusive bounds."""
    root = out / "altered-target"
    base = Path("source/subsystems/compiler")
    pipeline = base / "psi-to-native/pipeline"
    emit = pipeline / "03_emit/05_machine-program-to-verified-image"
    evidence = base / "psi/progress_evidence.omg"
    library = Path("source/library/core/concurrency")
    x64, arm = emit / "emit.omg", emit / "emit_arm64.omg"
    controls = [
        (path, "target_publishable", "publishable", i)
        for path, i in ((x64, 1), (arm, 1), (arm, 2))
    ] + [
        (base / "psi-to-native/driver/driver.omg", "1 -> |x64|::emit_x64_with_ready_plan",
         "1 -> |x64|::emit_x64_append_plan", 1),
        (pipeline / "00_admit/00_published-psi-to-target-program/admit.omg",
         "target_publishable", "publishable", 1),
        (emit / "wasm/lower_wasm.omg", "!|evidence|::target_rows(ir)", "false", 1),
        (evidence, "ordinary(ir, ir.inst_count)", "true", 1),
        (evidence, "!|sync_report|::executable_tag(|sync_report|::source_effect(ir.insts[i].op, ir.insts[i].imm))", "false", 1),
        (evidence, "use sync-executable/report.omg as sync_report;",
         "use other.omg as sync_report;", 1),
        (evidence, "ir.insts[i].op <= |psi|::OP_LOCK_TRY", "ir.insts[i].op < |psi|::OP_LOCK_TRY", 1),
        (evidence, "target_rows(ir) && publishable", "target_rows(ir) || publishable", 1),
        (base / "psi/psi.omg", "OP_SIGNAL_WAIT: u8 = 173", "OP_SIGNAL_WAIT: u8 = 178", 1),
        (library / "atomic.omg", "FenceOrdering);", "FenceOrdering) {}", 1),
        (library / "fence_ordering.omg", "case Receive;", "case Relaxed;", 1),
    ]
    originals = {path: (omega / path).read_text() for path, *_ in controls}
    for path, text in originals.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text)
    for path, old, new, index in controls:
        original = originals[path]
        parts = original.split(old)
        if len(parts) != (3 if path == arm else 2):
            raise RuntimeError(f"Unexpected guard multiplicity in {path}")
        (root / path).write_text(old.join(parts[:index]) + new + old.join(parts[index:]))
        report = verify.run([lean, "-DwarningAsError=true", "--run", "PsiCompilerTargetsCheck.lean",
                             root], cwd=SOURCE, env=env, expected=(1,))
        (root / path).write_text(original)
        if "Changed target guard" not in report:
            raise RuntimeError(f"Unexpected compiler guard diagnostic: {report}")
    print(f"Rejected {len(controls)} altered target gates and declarations.", flush=True)
