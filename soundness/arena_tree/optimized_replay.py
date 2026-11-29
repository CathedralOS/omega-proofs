"""Replay the optimized scheduler and check the named lambda against its caller's goal."""

import argparse
import json
from pathlib import Path

from soundness.arena_tree import (
    arena_summary,
    cache_journal as journal,
    current_observer,
    rust_return_rules,
    scheduler_trace,
)
from soundness.driver_flow import paired_routes
from soundness.driver_flow.mir import compile_mir
from soundness.ground.declarations import KERNEL
from soundness.strengthening.grant_consistency_check import module_runner, reject_in_theorem

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / "inference_cache"
DRIVER = HERE.parent / "driver_flow"


def physical_rows(heap):
    return journal.lean_list(
        f"({journal.lean_key(h)},{arena_summary.render_row(r)})" for h, r in heap.items()
    )


def return_samples(case):
    key, seq = journal.lean_key, journal.lean_list
    returns = (e for e in case.events if e.kind in ("hit", "after"))
    return seq(
        f"(⟨.{'hit' if e.kind == 'hit' else 'store'},{seq(map(key, e.bindings))},"
        f"{e.key[0]},{key(e.key[1])},{key(e.result)}⟩,{physical_rows(snapshot)})"
        for e, snapshot in zip(returns, case.return_rows, strict=True)
    )


def fixture(capture, pairs):
    case, wrong = capture.cases["lambda"], capture.cases["wrong"]
    key, seq = journal.lean_key, journal.lean_list
    rows = case.exit.rows
    ids = list(rows)
    witness, goal = case.entry.witness, case.entry.goal
    domain, body = rows[witness][1]
    expected_domain, codomain = rows[goal][1]
    domain_check, body_check = case.comparisons

    def bounds(endpoint):
        return seq(f"({key(h)},{arena_summary.opt(b)})" for h, (b, _) in endpoint.summaries.items())

    def declaration(d):
        value = "none" if d.body is None else f"(some {key(d.body)})"
        return f"⟨{str(d.ordinary).lower()},{d.arity},{key(d.type)},{value}⟩"

    returns = [e for e in case.events if e.kind in ("hit", "after")]
    (domain_type,) = {e.result for e in returns if not e.bindings and e.key[1] == domain}
    expected, actual = wrong.run.outcome.args

    def observed_events(c):
        stamps = []
        for e in c.events:
            if e.kind == "before":
                continue
            scope, subject = e.key
            result = "none" if e.result is None else f"(some {key(e.result)})"
            stamps.append(f"(.{e.kind if e.kind != 'after' else 'store'},{scope},{key(subject)},{result})")
        return seq(stamps)

    values = {
        "TRACES": scheduler_trace.render(capture.runs, pairs),
        "POSITIVE_EVENTS": observed_events(case),
        "NEGATIVE_EVENTS": observed_events(wrong),
        "GRANTED": seq(map(str, capture.grant.granted)),
        "USED": seq(map(str, capture.grant.used)),
        "MISSING": seq(map(str, capture.grant.missing)),
        "ROWS": physical_rows(rows),
        "DECLARATIONS": seq(map(declaration, case.declarations)),
        "BOUNDS": bounds(case.exit),
        "WRONG_BOUNDS": bounds(wrong.exit),
        "RETURNS": return_samples(case),
        "W_RANK": str(ids.index(witness)),
        "G_RANK": str(ids.index(goal)),
        "LEVEL": str(rows[domain_type][1][0]),
        "NEG_EXPECTED": key(journal.handle(expected)),
        "NEG_ACTUAL": key(journal.handle(actual)),
        "EXPECTED_TEXT": json.dumps(expected),
        "ACTUAL_TEXT": json.dumps(actual),
    }
    values.update(
        {
            n: key(h)
            for n, h in {
                "WITNESS": witness,
                "GOAL": goal,
                "DOMAIN": domain,
                "BODY": body,
                "EXPECTED_DOMAIN": expected_domain,
                "CODOMAIN": codomain,
                "DOMAIN_TYPE": domain_type,
                "BODY_TYPE": body_check.left,
                "CARRIER": domain_check.carrier,
                "BODY_CARRIER": body_check.carrier,
                "NEG_WITNESS": wrong.entry.witness,
                "NEG_GOAL": wrong.entry.goal,
            }.items()
        }
    )
    source = (HERE / "OptimizedCheck.lean.in").read_text(encoding="utf8")
    for name, value in values.items():
        source = source.replace("@@" + name + "@@", value)
    if "@@" in source:
        raise ValueError("Incomplete optimized replay fixture")
    return source


def check_axioms(report, namespace, expected):
    output = " ".join(report.split())
    for name, axioms in expected.items():
        theorem = f"'{namespace}.{name}'"
        message = f"depends on axioms: [{axioms}]" if axioms else "does not depend on any axioms"
        if f"{theorem} {message}" not in output:
            raise RuntimeError(f"Unexpected proof dependencies for {theorem}")


def compile_model(lean, out, modules, sources, extra=()):
    # Recompile the dependency chain rooted at this compiler's generated
    # program. The external directories supply its unchanged mathematical dependencies.
    driver = (
        "Compiled",
        "InferredHandles",
        "CompiledHandles",
        "RootCheck",
        "CallTrace",
        "ObservedHandleStep",
        "ObservedScopeStep",
        "RecordedScheduler",
        "PairedRoutes",
        "CallNesting",
    )
    math = (
        "RuntimeArena",
        "SessionCache",
        "RuntimeJudgment",
        "RuntimeSignature",
        "RuntimeGrantPaths",
        "DirectLambdaReturn",
        "ReturnSequence",
        "ReturnRules",
        "CallChildren",
        "TypedReturns",
    ) + extra
    usual = "propext, Classical.choice, Quot.sound"
    sequence = "propext, Quot.sound"
    controls = {
        "ReturnSequence": {
            "check_sound": sequence,
            "entries_calls": sequence,
            "return_at_final": sequence,
            "Example.structural_controls": "",
            "Example.hit_typed": sequence,
        },
        "ContextReturns": {
            "check_sound": usual, "return_at_final": usual, "hit_origin": usual,
            "locals_stack": usual, "stack_unique": sequence, "cache_typed": sequence,
            "uniform_typed": sequence, "Example.base_scope": sequence, "Example.same_and_other": usual,
        },
        "VariableReturnRule": {
            "verified": usual, "Examples.shifted_middle": usual, "Examples.changed_return_refused": sequence,
        },
        "ScopeObservations": {"lookup_path": usual, "same_scope": usual},
        "ContextFormation": {
            "sound": usual, "Example.parent_reuse": sequence, "Example.typed_sibling": usual,
        },
        "ClosedFormation": {
            "transported": usual, "closed_synthesis": usual, "uniform": usual, "Example.dependent_binder": usual,
            "check_of_stored": usual, "check_of_receipt": usual, "stored_formation": usual,
            "Example.observed_counts": sequence,
        },
        "LambdaChecks": {"public_check": usual},
        "ReturnRules": {
            "verified": usual,
            "snapshot_declarations": usual,
            "Example.pi_child_returns": "propext",
            "Example.literal_and_name": "propext",
        },
    }
    run = module_runner(lean, out, modules, compile_modules=driver + math)
    for directory, names in ((DRIVER, driver), (CACHE, math)):
        for name in names:
            source = (
                sources[name]
                if name in sources
                else (directory / (name + ".lean")).read_text(encoding="utf8")
            )
            status, report = run(name, source)
            if status or "sorryAx" in report:
                raise ValueError(report)
            if name in controls:
                check_axioms(report, f"Omega.Strengthening.Runtime.{name}", controls[name])
    return run


def prove(lean, out, modules, sources, capture, pairs):
    run = compile_model(lean, out, modules, sources)
    source = fixture(capture, pairs)
    status, report = run("OptimizedCheck", source)
    if status or "sorryAx" in report:
        raise ValueError(report)
    usual = "propext, Classical.choice, Quot.sound"
    axioms = dict.fromkeys(
        (
            "all_cache_events", "same_returns", "source_children", "mismatched_children_or_heaps",
            "at_return", "every_return", "checked", "authorized", "wrong_goal_refused",
        ),
        usual,
    )
    axioms.update(grants_reported="propext")
    check_axioms(report, "Omega.Strengthening.Runtime.OptimizedCheck", axioms)
    reject_in_theorem(
        run, source, "WrongReturnedType", "r.term r.result", "r.term r.term", "at_return"
    )
    return report


def check(lean, compiler, out, modules):
    compiler, out = compiler.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    kernel = compiler / KERNEL
    mir = compile_mir(compiler)
    rust_return_rules.check(mir, compiler)
    typing = (kernel / "typing.rs").read_text(encoding="utf8")
    term = (kernel / "term.rs").read_text(encoding="utf8")
    sources, pairs = paired_routes.bundle(mir, typing, term)
    paired_routes.bundle_controls(mir, typing, term)
    capture = current_observer.run(compiler, out / "public-check")
    return prove(lean, out, modules, sources, capture, pairs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--modules", required=True, nargs="+", type=Path)
    args = parser.parse_args()
    print(check(args.lean, args.compiler, args.out, args.modules))
