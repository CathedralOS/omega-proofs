"""Check the production variable cases and their capture-free dependent interpretation."""
import argparse
import os
from pathlib import Path
import re
import subprocess

from soundness.levels.check_rust import ROOT, VERUS, replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
KERNEL = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical")


def extracted(compiler):
    src = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    layout = unique_match(term, r"^term_layout! \{(.*?)^\}")
    for row in ("Pi { domain: 0, codomain: 1 }", "Lambda { domain: 0, body: 1 }",
                "Apply { function: 0, argument: 0 }"):
        if row not in [line.strip() for line in layout.splitlines()]:
            raise ValueError(f"unexpected binder layout for {row}")
    body = unique_match(src, r"fn leaf\(self, arena: &mut TermArena, term: TermHandle, scope: u32\) -> Result<TermHandle, u32> \{\s*match \(self, arena\.node\(term\)\) \{(.*?)^        \}")
    kept = unique_match(body, r"^            (\(Self::Shift \{ amount \}, Term::Variable\(index\)\).*?)\n            \(Self::Levels")
    fallback = unique_match(body, r"^            (_ => Ok\(term\),)\s*\Z")
    other = body.split(kept, 1)[1].split(fallback, 1)[0]
    if re.findall(r"Self::(\w+)", other) != ["Levels", "Levels", "Constants"] or re.search(r"^\s*_ =>", other, re.M):
        raise ValueError("omitted branches must apply exclusively to other modes")
    code = (HERE / "variables.rs.in").read_text(encoding="utf8")
    for k, v in {
        "REMAPPING": unique_match(src, r"^(enum Remapping<'a> \{.*?^\})"),
        "CHILD": unique_match(src, r"fn child_scope\(self, scope: u32, binders: u32\) -> u32 (\{.*?^    \})"),
        "VAR_ARMS": kept, "FALLBACK": fallback,
    }.items():
        code = replace_once(code, "@@" + k + "@@", v)
    return code


def check(lean, verus, compiler, out):
    head = subprocess.check_output(["git", "-C", compiler, "rev-parse", "HEAD"], text=True).strip()
    if head != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("unexpected Omega revision")
    subprocess.run(["git", "-C", compiler, "diff", "--quiet", "HEAD", "--",
                    str(KERNEL / "term.rs"), str(KERNEL / "substitution.rs")], check=True)
    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {VERUS}")
    code = extracted(compiler)
    verify_case(verus, out, "variable_leaves", code)
    controls = [
        ("wrong_cutoff", "if *index >= scope", "if *index > scope", "postcondition not satisfied"),
        ("capture_argument", "shift(arena, argument, 0, scope)", "shift(arena, argument, 0, 0)", "postcondition not satisfied"),
        ("wrong_argument", "shift(arena, argument, 0, scope)", "shift(arena, term, 0, scope)", "postcondition not satisfied"),
        ("wrong_decrement", "let index = index - 1;", "let index = *index;", "postcondition not satisfied"),
        ("lost_binder", ".checked_add(binders)", ".checked_add(0)", "postcondition not satisfied"),
        ("unsafe_depth", "requires binder_sensitive(self) ==> scope as nat + binders <= u32::MAX,",
         "requires true,", "precondition not satisfied"),
        ("unsafe_shift", ", fits(self,old(arena).node,scope),", ",", "precondition not satisfied"),
    ]
    for name, old, new, diagnostic in controls:
        verify_case(verus, out, name, replace_once(code, old, new), diagnostic)
    lean_version = subprocess.check_output([lean, "--version"], encoding="utf8")
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {expected}," not in lean_version:
        raise ValueError(f"expected Lean {expected}")
    out = out.resolve()
    lean = str(lean)
    lean_pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {lean_pin}," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"expected Lean {lean_pin}")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run([lean, "-DwarningAsError=true", "-o", out / "Dependent.olean", "Dependent.lean"],
                   cwd=HERE.parent / "dependent", env=env, check=True, capture_output=True)
    proof = subprocess.run([lean, "-DwarningAsError=true", HERE / "Variables.lean"], env=env, capture_output=True,
                           encoding="utf8")
    report = proof.stdout + proof.stderr
    (out / "dependent-remapping.log").write_text(report, encoding="utf8")
    if proof.returncode:
        raise ValueError(report)
    for name in ("erase_shift", "erase_substitution", "erase_plug", "raw_beta_preservation", "nested_open_argument"):
        deps = "does not depend on any axioms" if name == "nested_open_argument" else "depends on axioms: [propext, Quot.sound]"
        if f"'Omega.Remap.{name}' {deps}" not in report.splitlines():
            raise ValueError(report)
    bad = out / "Captured.lean"
    bad.write_text(replace_once((HERE / "Variables.lean").read_text(encoding="utf8"),
                                "if i = d then shift 0 d a", "if i = d then a"), encoding="utf8")
    p = subprocess.run([lean, "-DwarningAsError=true", bad], env=env, capture_output=True, encoding="utf8")
    rejection = p.stdout + p.stderr
    (out / "Captured.log").write_text(rejection, encoding="utf8")
    if not p.returncode or "error:" not in rejection or "nested_open_argument' depends on axioms: [sorryAx]" not in rejection:
        raise ValueError(f"expected the captured open-argument example to fail:\n{rejection}")
    print("Variable remapping, binder depths and dependent substitution checked; eight mutations were refused.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default="verus")
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, default=ROOT / ".out/remap-leaves")
    args = p.parse_args()
    check(args.lean, args.verus, ROOT / ".omega", args.out)
