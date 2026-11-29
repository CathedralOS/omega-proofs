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


def check_module(run, module, reports, directory=HERE):
    source = (directory / (module + ".lean")).read_text(encoding="utf8")
    status, report = run(module, source)
    if status or "sorryAx" in report:
        raise RuntimeError(report)
    for theorem, expected in reports.items():
        if not expected and report.splitlines().count(f"'{theorem}' does not depend on any axioms") == 1:
            continue
        lists = re.findall(
            rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$",
            report,
            re.MULTILINE,
        )
        if len(lists) != 1 or tuple(x.strip() for x in lists[0].split(",")) != expected:
            raise RuntimeError(f"Unexpected axiom report for {theorem}:\n{report}")
    return source


def reject_in_theorem(run, source, name, before, after, theorem):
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


def module_runner(lean, out, module_dirs, *, compile_modules=()):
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
        compiled = (
            "GrantConsistency",
            "CompiledStrict",
            "StoredGraph",
            "OrdinarySynthesis",
            "DecodedCache",
            "SessionCache",
            "SessionBindings",
            "VariableWrites",
            "PhysicalBinderWrites",
            "VariableLift",
            "BinderWrites",
            "RuntimeTree",
            "RuntimeArena",
            "RuntimeJudgment",
            "RuntimeSignature",
            "RuntimePrefix",
            "SignatureProgram",
            "RuntimeSignatureLoop",
            "RuntimeCheck",
            "RuntimeHeadCheck",
            "SignatureEntries",
            "SignatureInvocations",
            "OrdinaryInference",
            "PhysicalApplicationMiss",
            "BinderProgram",
            "BinderExecution",
            "RecursiveBinder",
            "SharedCacheProgram",
            "SharedCacheExecution",
            "RecursiveInference",
            "RecursiveRefinement",
            "RecursiveCacheReplay",
            "ScopedInference",
            "ScopeSession",
            "CallTrace",
            "ObservedHandleStep",
            "ObservedInvocation",
            "ObservedScopeStep",
            "RecordedScheduler",
            "PairedRoutes",
            "SchedulerCapture",
            "ValidateInference",
            "StampedInference",
            "ObservedLeafReturn",
            "InferenceAlignmentReplay",
            "FiniteScopeReplay",
            "RecordedScopes",
            "PhysicalScopeLookup",
            "PhysicalScopeJournal",
            "PhysicalScopeReadback",
            "PhysicalScopeCompleteness",
            "PhysicalScopeDriver",
            "InferenceCallTree",
            "CallNesting",
            "CheckCallLog",
            "CallAlignment",
            "ArenaOperations",
            "ArenaSummary",
            "ArenaAllocationLog",
            "AllocationExecution",
            "AllocationContract",
            "RecordedInsert",
            "ScopedStore",
            "ReflexiveConversion",
            "RecordedAllocation",
            "RecordedHistory",
            "OrdinaryAllocation",
            "AllocatorRun",
            "CheckFormed",
            "CheckFormedProtocol",
            "CheckSupport",
            "CheckProjection",
            "HeadSupport",
            "HeadProjection",
            "PhysicalCheckWindow",
            "WindowHead",
            "PhysicalCheckReturn",
            "WindowSupport",
            "FiniteCheckExecution",
            "AcceptedCheckGrants",
            "ArenaTransforms",
            "ArenaComparison",
            "CheckTranscript",
            "MatchedWrites",
            "CheckFormedSound",
            "CheckFormedEffects",
            "CheckFormedBound",
            "CheckSessionInference",
            "CheckFormedReachable",
            "CheckSession",
            "SessionInference",
            "RecursiveComparison",
            "HeadHistory",
            "ApplicationHistory",
            "BinderHistory",
            "ScopeHistory",
            "CachePrimitives",
            "ComparisonHistory",
            "RecursiveHistory",
            "LeafCacheProgram",
            "LeafCacheExecution",
            "RuntimePiComparison",
            "RuntimeHeadMachine",
            "RuntimeHeadBound",
            "SortProgram",
            "RuntimeHeadReduction",
            "RuntimeSortCallback",
            "RuntimeGrantPaths",
            "ApplicationMap",
            "BetaReadback",
            "ApplicationWrites",
            "Table",
            "Framing",
            "OrdinaryWire",
            "GrantComparison",
            "BinderWorld",
            "ArgumentSynthesis",
        )
        artifact = ["-o", name + ".olean"] if name in compiled or name in compile_modules else []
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

    return run


def check_proof(lean, out, module_dirs):
    run = module_runner(lean, out, module_dirs)
    usual = ("propext", "Classical.choice", "Quot.sound")
    source = check_module(run, "GrantConsistency", dict.fromkeys(THEOREMS, usual))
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
        reject_in_theorem(run, source, name, before, after, theorem)

    from soundness.strengthening.stored_graph_check import check_graph

    check_graph(run)
    from soundness.inference_cache.ordinary_check import check_ordinary_cache

    check_ordinary_cache(run)
    from soundness.ordinary_wire.check_lean import check_theorems

    check_theorems(run)

    namespace = "Omega.Strengthening.GlobalTerms."
    names = (
        "wire_checked_at_requested_type",
        "wire_comparison_needs_grant",
        "prepare_received_comparison",
        "compared_run",
        "compared_witness",
        "compared_interpretation",
        "compared_bottom_has_no_assignment",
        "compared_bottom_needs_grant",
    )
    comparison = check_module(
        run, "GrantComparison", {namespace + name: usual for name in names}
    )
    reject_in_theorem(
        run,
        comparison,
        "CompareInferredToItself",
        "(lower p.globals p.locals T) (.univ",
        "(lower p.globals p.locals I) (.univ",
        "compared_run",
    )
    reject_in_theorem(
        run,
        comparison,
        "AcceptFalseComparison",
        "some (true,remaining)",
        "some (false,remaining)",
        "compared_run",
    )
    reject_in_theorem(
        run,
        comparison,
        "InferRequestedTypeAsWitness",
        ".empty r.witness I')",
        ".empty r.expected I')",
        "prepare_received_comparison",
    )
    check_module(
        run,
        "GrantComparisonExample",
        {
            "Omega.Strengthening.GrantExample.eta_judgment": usual,
            "Omega.Strengthening.GrantExample.ordinary_check_refuses_eta": ("propext",),
        },
    )
    binder = check_module(run, "BinderWorld", {"Omega.Consistency.BinderWorld.ordinary_engine": usual})
    reject_in_theorem(
        run, binder, "ReturnSubjectAsItsType", "Inferred u Γ t T :=",
        "Inferred u Γ t t :=", "ordinary_engine",
    )
    namespace = "Omega.Strengthening.ArgumentSynthesis."
    synthesis = check_module(
        run, "ArgumentSynthesis",
        {namespace + name: usual for name in ("replay", "source_application", "wire_synthesis")},
    )
    reject_in_theorem(
        run, synthesis, "AcceptFalseArgument", "= some (true,last)", "= some (false,last)",
        "source_application",
    )
    reject_in_theorem(
        run, synthesis, "SubstituteFunctionForArgument", "Strengthening.plug arg B",
        "Strengthening.plug fn B", "source_application",
    )
    check_module(
        run, "ArgumentSynthesisExample",
        {
            namespace + "Example.equal_universes_do_not_imply_membership": usual,
            namespace + "Example.level_representations": usual,
            namespace + "Example.eta_beneath_eta_annotation": usual,
            namespace + "Example.lambda_with_eta_body": usual,
            namespace + "Example.lambda_over_eta_annotation": usual,
            namespace + "Example.pi_over_eta_annotation": usual,
            namespace + "Example.no_ordinary_formation": ("propext", "Quot.sound"),
            namespace + "Example.no_ordinary_binder_context": ("propext", "Quot.sound"),
            namespace + "Example.nested_typed": usual,
            namespace + "Example.different_function_refused": usual,
            namespace + "Example.ordinary_inference_stops": ("propext",),
            namespace + "Example.no_ordinary_synthesis": ("propext",),
        },
    )
    return run


def check(lean, compiler, out, module_dirs):
    from soundness.ordinary_wire.check_lean import check_examples
    from soundness.receiver.example import run_example

    run = check_proof(lean, out, module_dirs)
    check_examples(run, compiler, out)
    cache = run_example(compiler, out, "closed_inference_cache")
    (out / "closed_inference_cache.log").write_text(cache, encoding="utf8")
    if (
        "Closed identity reused its dependent type handle; open variable followed each sibling binder."
        not in cache.splitlines()
    ):
        raise RuntimeError(cache)
    report = run_example(compiler, out, "universal_grants")
    (out / "universal_grants.log").write_text(report, encoding="utf8")
    expected = {
        "Universal grants: both literal levels matched all receiver decisions.",
        "Granted type families: both eta directions and both controls matched.",
        "Nested applications: both eta conversions passed and the distinct function failed at its argument.",
        "Binder annotations: the eta-indexed type passed and the wrong argument was refused.",
    }
    if not expected.issubset(report.splitlines()):
        raise RuntimeError(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", nargs="+", type=Path, required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.modules)
