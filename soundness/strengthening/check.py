"""Check declaration strengthening and independently remove dependency premises."""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def check(lean, out):
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {pin}," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"expected Lean {pin}")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run([lean, "-DwarningAsError=true", "-o", out / "Closure.olean", "Closure.lean"],
                   cwd=HERE.parent / "closure", env=env, capture_output=True, check=True)

    def run(file):
        result = subprocess.run([lean, "-DwarningAsError=true", file], env=env,
                                capture_output=True, encoding="utf8")
        report = result.stdout + result.stderr
        (out / (file.stem + ".log")).write_text(report, encoding="utf8")
        return result.returncode, report

    source = HERE / "Strengthening.lean"
    code, report = run(source)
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
    original = source.read_text(encoding="utf8")
    for name, before, after, theorem in controls:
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/strengthening")
    args = parser.parse_args()
    check(args.lean, args.out)
