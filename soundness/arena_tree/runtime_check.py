"""Prove ordinary physical readback and replay actual generational handles in Lean."""

import argparse
from pathlib import Path

from soundness.arena_tree.check import run_public
from soundness.driver_flow import application_map, signature_check
from soundness.strengthening.grant_consistency_check import (
    check_module,
    module_runner,
    reject_in_theorem,
)

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / "inference_cache"
CASES = {
    "inference": ("WITNESS", "RESULT", "APPLY"),
    "reused": ("PARENT", "STALE", "LOCAL"),
    "application": ("OPEN_APPLICATION", "OPEN_RESULT"),
    "rootcheck": ("ROOT_INFERRED", "ROOT_GOAL", "ROOT_OTHER"),
    "dangling": ("DANGLING",),
    "names": ("ALIAS", "GOAL"),
}


def fixture(output):
    physical_decls = []
    grants = None
    prefix = None
    rows = {}
    roots = {}
    current = None
    for line in output.splitlines():
        if not line.startswith("physical "):
            continue
        tag, *args = line.split()[1:]
        if tag == "case":
            (current,) = args
            if current not in CASES or current in rows:
                raise ValueError(line)
            rows[current] = []
            continue
        if current is None or current in roots:
            raise ValueError(line)

        def numbers(fields):
            values = [int(field) for field in fields]
            if any(i < 0 or i >= 2**32 for i in values):
                raise ValueError(fields)
            return values

        def key(fields):
            slot, generation = numbers(fields)
            return f"⟨{slot},{generation}⟩"

        if tag == "roots" and len(args) == 2 * len(CASES[current]):
            roots[current] = [key(args[i : i + 2]) for i in range(0, len(args), 2)]
        elif tag == "prefix" and current == "names" and prefix is None and len(args) == 8:
            prefix = [key(args[i : i + 2]) for i in range(0, 8, 2)]
        elif tag == "grants" and current == "names" and grants is None:
            grants = numbers(args)
        elif tag == "declaration" and current == "names":
            kind, arity = numbers(args[:2])
            if kind not in (0, 1):
                raise ValueError(line)
            body = "none" if args[4:] == ["-"] else "some " + key(args[4:])
            physical_decls.append(
                f"⟨{str(bool(kind)).lower()},{arity},{key(args[2:4])},{body}⟩"
            )
        elif tag == "row" and len(args) >= 4:
            handle, op, payload = key(args[:2]), args[2], args[3:]
            if op in {"var", "const", "univ"} and len(payload) == 1:
                name = {"var": "variable", "const": "constant", "univ": "sort"}[op]
                code = f".{name} {numbers(payload)[0]}"
            elif op in {"pi", "lam", "app"} and len(payload) == 4:
                name = {"pi": "pi", "lam": "lambda", "app": "apply"}[op]
                code = f".{name} {key(payload[:2])} {key(payload[2:])}"
            else:
                raise ValueError(line)
            rows[current].append(f"({handle},{code})")
        else:
            raise ValueError(line)
    if roots.keys() != CASES.keys() or any(not values for values in rows.values()):
        raise ValueError("Missing physical arena case or root")
    if grants is None:
        raise ValueError("Missing compiled assumption report")
    if prefix is None:
        raise ValueError("Missing declaration type and body inference results")
    declarations = [
        f"private def {name} : Rows := [{','.join(values)}]"
        for name, values in rows.items()
    ]
    src = (
        (HERE / "RuntimeExample.lean.in")
        .read_text(encoding="utf8")
        .replace("@@ROWS@@", "\n".join(declarations))
        .replace("@@GRANTS@@", str(grants))
    )
    for name, labels in CASES.items():
        for label, value in zip(labels, roots[name], strict=True):
            src = src.replace("@@" + label + "@@", value)
    for label, value in zip(("TYPE", "BODY", "TYPE_RESULT", "BODY_RESULT"), prefix, strict=True):
        src = src.replace("@@PREFIX_" + label + "@@", value)
    return src.replace("@@DECLS@@", "[" + ",".join(physical_decls) + "]")


def check(lean, compiler, out, modules):
    run = module_runner(lean, out, modules)
    ns = "Omega.Strengthening.Runtime."
    usual = ("propext", "Classical.choice", "Quot.sound")
    check_module(
        run,
        "RuntimeTree",
        {ns + "scope_exact": ("propext", "Quot.sound"), ns + "graph_readback": usual},
        CACHE,
    )
    check_module(
        run,
        "RuntimeArena",
        {ns + "ordered_readback": usual, ns + "physical_readback": usual},
        CACHE,
    )
    judgment = check_module(
        run,
        "RuntimeJudgment",
        dict.fromkeys(
            (
                ns + name
                for name in (
                    "physical_typing_iff",
                    "physical_return",
                    "physical_keys",
                    "arena_handle_return",
                )
            ),
            usual,
        ),
        CACHE,
    )
    reject_in_theorem(
        run,
        judgment,
        "ReturnOriginalSubject",
        "PhysicalTyping read s q.context q.term k :=",
        "PhysicalTyping read s q.context q.term q.term :=",
        "arena_handle_return",
    )
    declarations = check_module(
        run,
        "RuntimeSignature",
        dict.fromkeys(
            (
                ns + name
                for name in (
                    "declaration_readback",
                    "signature_readback",
                    "named_result",
                    "authorized_physical_result",
                )
            ),
            usual,
        ),
        CACHE,
    )
    reject_in_theorem(
        run,
        declarations,
        "CertifyWithoutGrants",
        "found.all (fun i => grants.contains i) = true",
        "True",
        "authorized_physical_result",
    )
    reject_in_theorem(
        run,
        declarations,
        "ReturnTheBodyAsType",
        "Reads read entry.type x → Reads read k x",
        "Reads read k x → Reads read k x",
        "named_result",
    )
    paths = check_module(
        run,
        "RuntimeGrantPaths",
        {
            **dict.fromkeys(
                (
                    ns + name
                    for name in (
                        "physical_edges",
                        "physical_opaque",
                        "lift_key_path",
                        "lower_dense_path",
                        "key_declaration_paths",
                        "key_report_iff",
                        "authorized_key_result",
                    )
                ),
                usual,
            ),
            ns + "completed_physical_report": ("propext", "Quot.sound"),
        },
        CACHE,
    )
    reject_in_theorem(
        run,
        paths,
        "LosePathDeclarationIdentity",
        "roots (.declaration i) := by",
        "roots (.declaration (i + 1)) := by",
        "key_declaration_paths",
    )
    reject_in_theorem(
        run,
        paths,
        "ForgetRequestedTypeKey",
        "heapRoots [] q.term ids[e.val]",
        "heapRoots [] q.term q.term",
        "authorized_key_result",
    )
    prefix = check_module(
        run,
        "RuntimePrefix",
        {
            ns + "checked_from_result": ("propext", "Quot.sound"),
            **{
                ns + name: usual
                for name in ("prefix_signature", "project_prefix", "prefix_checks_form_signature")
            },
        },
        CACHE,
    )
    reject_in_theorem(
        run, prefix, "UseNextDeclaration", "actual.take i", "actual.take (i+1)",
        "prefix_checks_form_signature",
    )
    reject_in_theorem(
        run, prefix, "ReturnWrongDeclaredType",
        "Checks s .empty t T :=", "Checks s .empty t (.univ 0) :=", "checked_from_result",
    )
    application_map.check(run)
    app = check_module(
        run,
        "ApplicationWrites",
        {
            ns + "erase_plug": ("propext", "Quot.sound"),
            ns + "replaced_from_heap": ("propext", "Quot.sound"),
            **{
                ns + name: usual
                for name in (
                    "read_replaced",
                    "heap_application_write",
                    "application_write",
                    "compiled_application_history",
                    "arena_application_return",
                    "semantic_application_write",
                )
            },
        },
        CACHE,
    )
    application_map.reject_capture(run, app)
    reject_in_theorem(
        run,
        app,
        "ReturnApplicationSubject",
        "q.context q.term k :=",
        "q.context q.term q.term :=",
        "arena_application_return",
    )
    signature_check.check(run, compiler, CACHE)
    receiver = check_module(
        run, "RuntimeReceiver", {ns + "authorized_ordinary_writes": usual}, CACHE
    )
    reject_in_theorem(
        run, receiver, "ForgetRequestedRoot", "heapRoots [] q.term ids[e.val]",
        "heapRoots [] q.term q.term", "authorized_ordinary_writes",
    )
    root = check_module(
        run,
        "RuntimeCheck",
        {
            ns + "Root.equalRows_read": usual,
            **dict.fromkeys(
                (
                    ns + "Root." + name
                    for name in (
                        "physical_children",
                        "checked_structural",
                        "authorized_structural",
                    )
                ),
                usual,
            ),
        },
        CACHE,
    )
    reject_in_theorem(
        run,
        root,
        "ReadGoalAsInferred",
        "Reads read q.left t := by",
        "Reads read q.carrier t := by",
        "equalRows_read",
    )
    output = run_public(compiler, out, "ordinary_cases.rs", ("ordinary_row.rs",))
    status, log = run("RuntimeExample", fixture(output))
    if status or "sorryAx" in log:
        raise RuntimeError(log)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", type=Path, nargs="+", required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.modules)
