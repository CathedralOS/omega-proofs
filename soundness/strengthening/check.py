"""Check declaration strengthening and independently remove dependency premises."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import verify
from soundness.receiver.example import run_example


def check(lean, out, compiler=None):
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {pin}," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"expected Lean {pin}")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(out))
    from soundness.closure.library import core_source
    (out / "ClosureCore.lean").write_text(core_source(), encoding="utf8")
    subprocess.run([lean, "-DwarningAsError=true", "-o", "ClosureCore.olean", "ClosureCore.lean"],
                   cwd=out, env=env, capture_output=True, check=True)

    def run(file, compile=False):
        output = ["-o", out / (file.stem + ".olean")] if compile else []
        result = subprocess.run([lean, "-DwarningAsError=true", *output, file.name], env=env, cwd=file.parent,
                                capture_output=True, encoding="utf8")
        report = result.stdout + result.stderr
        (out / (file.stem + ".log")).write_text(report, encoding="utf8")
        return result.returncode, report

    source = HERE / "Strengthening.lean"
    code, report = run(source, compile=True)
    if code:
        raise RuntimeError(report)
    constructively = ("conversion_transport", "synth_transport", "reinterpret")
    classical = ("restrict_formed", "authorization", "demo_authorized", "demo_dependencies",
                 "ambient_conversion_breaks_strengthening", "needed_seen", "graph_authorization",
                 "worklist_authorization")
    for name in constructively + classical:
        deps = "[propext, Quot.sound]" if name in constructively else "[propext, Classical.choice, Quot.sound]"
        if f"'Omega.Strengthening.{name}' depends on axioms: {deps}" not in report.splitlines():
            raise RuntimeError(f"Unexpected axiom report for {name}:\n{report}")

    edges = "refs D.ty ++ (D.body.map refs).getD []"
    roots = "ctxRefs Γ ++ refs t ++ refs A"
    controls = (
        ("DropType", edges, "(D.body.map refs).getD []", "demo_dependencies"),
        ("DropBody", edges, "refs D.ty", "demo_dependencies"),
        ("DropContext", roots, "refs t ++ refs A", "neededRoots"),
        ("DropGoal", roots, "ctxRefs Γ ++ refs t", "neededRoots"),
        ("ForeignUnfold", "D.body = some b → Step s (.const i) (weaken b)",
         "D.body = some b → Step s (.const 0) (weaken b)", "step_transport"),
        ("DropWorklistBody", "[.term d.ty] ++ (d.body.map Node.term).toList",
         "[.term d.ty]", "needed_seen"),
    )
    arena = HERE / "ArenaGrants.lean"
    code, report = run(arena, compile=True)
    if code:
        raise RuntimeError(report)
    for name, deps in {
        "same_declarations": "[propext]",
        "completed_report": "[propext, Quot.sound]",
        "report_exact": "[propext, Quot.sound]",
        "grants_preserve_judgment": "[propext, Classical.choice, Quot.sound]",
    }.items():
        if f"'Omega.Strengthening.ArenaGrants.{name}' depends on axioms: {deps}" not in report.splitlines():
            raise RuntimeError(f"Unexpected axiom report for {name}:\n{report}")
    arena_controls = (
        ("RepeatFirstChild", "=> [.term a,.term b]", "=> [.term a,.term a]", "same_edges"),
        ("RepeatWitness", "ctx.map Vertex.term ++ [.term w,.term T]",
         "ctx.map Vertex.term ++ [.term w,.term w]", "same_roots"),
        ("ReportDefinitions", "rows i = some r ∧ r.body = none",
         "rows i = some r ∧ r.body.isSome", "opaque_iff"),
    )
    def check_mutation(file, name, before, after, theorem):
        original = file.read_text(encoding="utf8")
        if original.count(before) != 1:
            raise ValueError(f"Expected a unique {name} mutation")
        mutation = out / (name + ".lean")
        mutation.write_text(original.replace(before, after), encoding="utf8")
        code, report = run(mutation)
        # Lean numbers each source error. Pin it to the theorem that should
        # detect the mutation even when downstream proofs produce other errors.
        changed = mutation.read_text(encoding="utf8").splitlines()
        start = next(i for i, line in enumerate(changed, 1) if f"theorem {theorem} " in line)
        end = next((i for i, line in enumerate(changed, 1) if i > start and line and not line[0].isspace()), len(changed)+1)
        if not code or not any(f".lean:{i}:" in report for i in range(start, end)) or "error:" not in report:
            raise RuntimeError(f"Expected {name} to invalidate {theorem}:\n{report}")

    for file, edits in [(source, controls), (arena, arena_controls)]:
        for edit in edits:
            check_mutation(file, *edit)

    code, report = run(HERE / "NestedArena.lean")
    if code:
        raise RuntimeError(report)
    expected = ("'Omega.Strengthening.ArenaGrants.Example.ordinary_request' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]")
    if expected not in report.splitlines():
        raise RuntimeError(report)
    fixture = out / "nested-arena.txt"
    fixture.write_text("\n".join(line.removeprefix("fixture ") for line in report.splitlines()
                                 if line.startswith("fixture ")) + "\n", encoding="utf8")
    observed = run_example(compiler or verify.COMPILER, out, "nested_grants", fixture)
    (out / "nested-receiver.log").write_text(observed, encoding="utf8")
    if "Nested grants: 4 accepted, 60 refused, changed request refused." not in observed.splitlines():
        raise RuntimeError(observed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/strengthening")
    args = parser.parse_args()
    check(args.lean, args.out, args.compiler)
