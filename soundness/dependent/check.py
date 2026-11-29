"""Check dependent substitution, beta preservation, and two discriminating mutations."""
import argparse
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(lean, out):
    version = subprocess.check_output([lean, "--version"], encoding="utf8")
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {pin}," not in version:
        raise ValueError(f"expected Lean {pin}, got {version}")
    out.mkdir(parents=True, exist_ok=True)
    original = HERE / "Dependent.lean"
    source = original.read_text(encoding="utf8")

    def run(file):
        p = subprocess.run([lean, "-DwarningAsError=true", file], capture_output=True, text=True, encoding="utf8")
        report = p.stdout + p.stderr
        (out / (file.stem + ".log")).write_text(report, encoding="utf8")
        return p.returncode, report

    code, report = run(original)
    if code:
        raise RuntimeError(report)
    names = ("rename_typed", "substitution", "beta_preservation", "dependent_example", "codomain_depends_on_argument")
    for name in names:
        deps = "propext" if name == "codomain_depends_on_argument" else "propext, Quot.sound"
        if f"'Omega.Dependent.{name}' depends on axioms: [{deps}]" not in report.splitlines():
            raise RuntimeError(f"unexpected dependencies for {name}:\n{report}")

    controls = [
        ("Captured", "fun i => wk (s i)", "fun i => ren (fun _ => (0 : Fin (n+1))) (s i)",
         ("is not definitionally equal to target", "upS s")),
        ("WrongCodomain", "HasType 0 .empty (.lam U₀ (.var 0)) (.pi U₀ U₀) := by",
         "HasType 0 .empty (.lam U₀ (.var 0)) (.pi U₀ (.univ .strict zero)) := by",
         ("Type mismatch", "Kind.strict zero")),
    ]
    for name, old, new, messages in controls:
        if source.count(old) != 1:
            raise ValueError(f"expected one mutation site for {name}")
        file = out / (name + ".lean")
        file.write_text(source.replace(old, new), encoding="utf8")
        code, report = run(file)
        if not code or any(msg not in report for msg in messages):
            raise RuntimeError(f"{name} did not fail the expected proof obligation:\n{report}")
    print("Dependent substitution and beta preservation passed; capture and wrong codomain were refused.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, default=ROOT / ".out/dependent")
    args = p.parse_args()
    check(args.lean, args.out)
