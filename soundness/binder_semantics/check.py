"""Check nested dependent binder congruence and five scope/structure mutations."""
import argparse
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMES = (
    "extend_eq", "nested_sound", "nested_spaces", "check_derives", "derives_check",
    "check_sound", "Example.leaf_sound", "Example.checked_mixed",
    "Example.mixed_spaces_match", "Example.diagonal_example", "Example.capture_example",
    "Example.local_family_equality",
    "Example.mismatch_refused", "Example.changed_domain_refused",
    "Example.changed_codomain_refused", "Example.crossed_binders_refused",
)
CHILD = "check lc Γ a c && check lc (.extend Γ a) b e"
CONTROLS = [
    ("WrongBinder", CHILD, CHILD.replace("extend Γ a", "extend Γ c"), "checked_mixed"),
    ("SkipDomain", CHILD, "check lc (.extend Γ a) b e", "changed_domain_refused"),
    ("SkipCodomain", CHILD, "check lc Γ a c", "changed_codomain_refused"),
    ("CrossedBinders", "  | _, _ => false\n\nabbrev Accepts",
     "  | .pi a b, .sigma c e => " + CHILD + "\n  | _, _ => false\n\nabbrev Accepts",
     "crossed_binders_refused"),
    ("Capture", "def returnOuter : Ty Atom 0 := .sigma (.leaf .any) (.pi (.leaf .any) (.leaf (.ref 1)))",
     "def returnOuter : Ty Atom 0 := .sigma (.leaf .any) (.pi (.leaf .any) (.leaf (.ref 0)))",
     "capture_example"),
]


def check(lean, out):
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    version = subprocess.check_output([lean, "--version"], text=True)
    if f"version {pin}," not in version:
        raise ValueError(f"expected Lean {pin}, got {version}")
    source_file = HERE / "BinderSemantics.lean"
    source = source_file.read_text(encoding="utf8")
    out.mkdir(parents=True, exist_ok=True)

    def run(file):
        result = subprocess.run([lean, "-DwarningAsError=true", file], capture_output=True,
                                encoding="utf8")
        report = result.stdout + result.stderr
        (out / (file.stem + ".log")).write_text(report, encoding="utf8")
        return result.returncode, report

    code, report = run(source_file)
    if code:
        raise RuntimeError(report)
    for name in NAMES:
        deps = "propext, Quot.sound" if name == "nested_spaces" else "propext"
        expected = f"'Omega.BinderSemantics.{name}' depends on axioms: [{deps}]"
        if expected not in report.splitlines():
            raise RuntimeError(f"missing exact dependency report for {name}\n{report}")

    for name, old, new, witness in CONTROLS:
        if source.count(old) != 1:
            raise ValueError(f"{name} requires exactly one mutation site")
        mutant = source.replace(old, new)
        file = out / (name + ".lean")
        file.write_text(mutant, encoding="utf8")
        code, report = run(file)
        # Require an error inside the named concrete theorem, even if Lean
        # rejects an earlier abstract proof in the same counterfactual file.
        lines = mutant.splitlines()
        start = next(i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {witness} "))
        end = next((i for i in range(start, len(lines)) if not lines[i].strip()), len(lines))
        errors = re.findall(r":(\d+):\d+: error", report)
        if not code or not any(start <= int(row) <= end for row in errors):
            raise RuntimeError(f"{name} did not invalidate {witness}\n{report}")
    print(f"Nested Pi/Sigma semantics: {len(NAMES)} Lean axiom reports, {len(CONTROLS)} controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/binder-semantics")
    args = parser.parse_args()
    check(args.lean, args.out)
