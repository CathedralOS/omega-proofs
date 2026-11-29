"""Verify scoped term substitution together with the shift it calls."""
import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.levels.check_rust import ROOT, VERUS, replace_once, unique_match
from soundness.remap_leaves.check import extracted
from soundness.term_shift.check import KERNEL, annotated as verified_shift
from soundness.term_substitution.equations import equation
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def section(source, start, end):
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"Expected one {start!r} and {end!r} in the shift proof")
    return source[source.index(start):source.index(end, source.index(start))]


def annotated(compiler):
    shift = verified_shift(compiler)
    source = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    leaf = extracted(compiler)
    # Instantiate the same worklist and its invariants a second time. Both
    # instantiations share handles, syntax, arena adapters and termination rank.
    operations = (
        "wanted parts child_fits parts_fit compose safe_item safe_work safe_push "
        "safe_pop completes entered start_finish cache_ok record remap leaf "
        "preserves child_scope fits path_fits"
    ).split()
    def specialize(code):
        code = re.sub(r"\b(" + "|".join(operations) + r")\b", r"sub_\1", code)
        return (code.replace("shift_amount", "argument")
                .replace("argument:u32", "argument:TermHandle")
                .replace("k:u32", "k:TermHandle")
                .replace("k as nat", "k").replace("argument as nat", "argument"))

    fitted = section(shift, "spec fn path_fits(", "spec fn depth(")
    fitted = specialize(fitted.replace("k:nat", "k:TermHandle"))
    fitted = replace_once(fitted, "i<d || i+k<=u32::MAX",
                          "i!=d || d==0 || fits(meaning(k),0,d)")
    wanted = specialize(section(shift, "spec fn wanted(", "spec fn meanings("))
    wanted = replace_once(wanted, "lift(meaning(h),d as nat,argument)",
                          "replace(meaning(h),d as nat,meaning(argument))")
    helpers = specialize(section(shift, "proof fn child_fits(", "proof fn pushed("))
    cache = specialize(section(shift, "spec fn cache_ok(", "// A finite acyclic arena"))
    loop = specialize(section(shift, "#[verifier::loop_isolation(false)]", "spec fn weight("))
    guard = specialize(section(shift, "fn preserves(", "impl Remapping<'_>"))
    guard = replace_once(guard, "closed_lift(meaning(h),scope as nat,argument,required as nat)",
                         "closed_replace(meaning(h),scope as nat,meaning(argument),required as nat)")
    var_arm = unique_match(leaf, r"^            (\(Self::Substitute \{ argument \}, Term::Variable\(index\)\).*?^            \},)")
    var_arm = replace_once(var_arm, "shift(arena, argument, 0, scope)", "shift(argument, 0, scope)")
    shape = (HERE / "replacement.rs.in").read_text(encoding="utf8")
    shape = replace_once(shape, "@@VAR_ARM@@", var_arm)
    shape = replace_once(shape, "@@FALLBACK@@", unique_match(leaf,r"^            (_ => Ok\(term\),)"))
    # Shift and substitution share the same branch in the shipped child_scope.
    shift = replace_once(shift, "requires self is Shift,scope as nat+binders<=u32::MAX",
                         "requires (self is Shift || self is Substitute),scope as nat+binders<=u32::MAX")
    body = unique_match(source,r"pub fn substitute\(arena: &mut TermArena, body: TermHandle, argument: TermHandle\) -> TermHandle (\{.*?^\})")
    body = replace_once(body, "remap(arena, body, 0, Remapping::Substitute { argument })",
                        "proof {shape_rank();}\n    sub_remap(argument,body,0,Ghost(costs()))")
    wrapper = """fn substitute(body:TermHandle,argument:TermHandle)->(out:TermHandle)
        requires arena_shape(),obeys_key_model::<Key>(),sub_fits(meaning(body),0,argument),
        ensures meaning(out)==replace(meaning(body),0,meaning(argument)),
    """ + body
    return "\n".join((shift.rstrip()[:-1], fitted, wanted, helpers, cache, guard, shape, loop, wrapper, "}"))


def lean_bridge(lean, compiler, out, code):
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {pin}," not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"expected Lean {pin}")
    out = out.resolve()
    env = dict(os.environ, LEAN_PATH=str(out))
    for folder, name in (("dependent", "Dependent"), ("remap_leaves", "Variables")):
        subprocess.run([lean, "-DwarningAsError=true", "-o", out / (name + ".olean"), name + ".lean"],
                       cwd=HERE.parent / folder, env=env, capture_output=True, check=True)
    layout = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    template = (HERE / "Plug.lean.in").read_text(encoding="utf8")
    for name in ("lift", "replace"):
        template = replace_once(template, "@@" + name.upper() + "@@", equation(code, name))
    for tag, left, right in (("Pi", "domain", "codomain"), ("Lambda", "domain", "body"),
                             ("Apply", "function", "argument")):
        counts = re.findall(rf"^    {tag} \{{ {left}: (\d+), {right}: (\d+) \}}$", layout, re.M)
        if len(counts) != 1:
            raise ValueError(f"Expected the two ordered {tag} slots")
        template = replace_once(template, "@@" + tag.upper() + "@@", " ".join(counts[0]))
    file = out / "Plug.lean"
    file.write_text(template, encoding="utf8")
    result = subprocess.run([lean, "-DwarningAsError=true", file], env=env,
                            capture_output=True, encoding="utf8")
    report = result.stdout + result.stderr
    (out / "Plug.log").write_text(report, encoding="utf8")
    if result.returncode or "'Omega.TermSubstitution.encoded_plug' depends on axioms: [propext, Quot.sound]" not in report:
        raise ValueError(report)
    if "'Omega.TermSubstitution.under_two_lambdas' depends on axioms: [propext, Quot.sound]" not in report:
        raise ValueError(report)
    wrong = out / "WrongBinder.lean"
    wrong.write_text(replace_once(template, "| .lam A t => two 2 0 1", "| .lam A t => two 2 0 0"), encoding="utf8")
    result = subprocess.run([lean, "-DwarningAsError=true", wrong], env=env,
                            capture_output=True, encoding="utf8")
    report = result.stdout + result.stderr
    (out / "WrongBinder.log").write_text(report, encoding="utf8")
    if result.returncode == 0 or "unsolved goals" not in report or "case lam" not in report:
        raise ValueError(f"Expected loss of the lambda binder to fail the Lean bridge:\n{report}")
    # Change the Verus equation before translation, then demand that Lean
    # independently rejects the resulting capture of an open argument.
    captured = replace_once(code, "i==d {lift(a,0,d)}", "i==d {lift(a,0,0)}")
    wrong = out / "CapturedEquation.lean"
    wrong.write_text(replace_once(template, equation(code, "replace"), equation(captured, "replace")), encoding="utf8")
    result = subprocess.run([lean, "-DwarningAsError=true", wrong], env=env,
                            capture_output=True, encoding="utf8")
    report = result.stdout + result.stderr
    (out / "CapturedEquation.log").write_text(report, encoding="utf8")
    if result.returncode == 0 or "unsolved goals" not in report:
        raise ValueError(f"Expected the captured Verus equation to fail in Lean:\n{report}")


def check(lean,verus,compiler,out):
    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {VERUS}")
    code = annotated(compiler)
    verify_case(verus, out, "substitute", code)
    controls = (
        ("capture_argument", "Ok(shift(argument, 0, scope))", "Ok(argument)",
         "postcondition not satisfied"),
        ("retain_outer_index", "let index = index - 1;", "let index = *index;",
         "postcondition not satisfied"),
        ("replace_bound_variable", "std::cmp::Ordering::Less => Ok(term)",
         "std::cmp::Ordering::Less => Ok(argument)", "postcondition not satisfied"),
        ("lose_binder", "let d=sub_child_scope(argument,scope, binders);",
         "let d=sub_child_scope(argument,scope, 0);", "precondition not satisfied"),
        ("assume_nested_shift_fits", "i!=d || d==0 || fits(meaning(k),0,d)",
         "true", "precondition not satisfied"),
    )
    for name, before, after, diagnostic in controls:
        verify_case(verus, out, name, replace_once(code, before, after), diagnostic)
    lean_bridge(lean, compiler, out, code)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/term-substitution")
    args = parser.parse_args()
    check(args.lean, args.verus, ROOT / ".omega", args.out)
