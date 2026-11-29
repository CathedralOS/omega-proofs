"""Check the application spine up to the actual evaluator's beta back edge."""
import argparse
import os
from pathlib import Path
import re
import subprocess

from soundness.application_typed.check import ROOT, VERSION, annotated as application, check_lean as application_lean, source_at_pin
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
CONVERSION = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/conversion.rs"
BLOB = "06cc1e6df24b6b85cf3d4898899836bc62d2b107"


def source_at(compiler):
    def git(*args):
        return subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
    if git("rev-parse", "HEAD:" + CONVERSION) != BLOB or git("hash-object", CONVERSION) != BLOB:
        raise ValueError("Review the changed WHNF evaluator")
    return (compiler / CONVERSION).read_text(encoding="utf8")


def annotated(compiler, source):
    base = application(compiler, source_at_pin(compiler)).rstrip()[:-1]
    base = replace_once(base, "fn sub_remap(", "#[verifier::rlimit(30)]\nfn sub_remap(")
    template = (HERE / "evaluator.rs.in").read_text(encoding="utf8")
    focus = unique_match(source, r"^        (Term::Apply \{ function, \.\. \} => Some\(\(\*function, \d+\)\),)")
    push = unique_match(source, r"Some\(\(child, slot\)\) => \{\s*(frames\.push\(.*?;\s*current = \w+;)\s*\}")
    pop = unique_match(source, r"while let Some\(\(parent, slot\)\) = (frames\.\w+\(\)) \{")
    beta = unique_match(source, r"\(Term::Apply \{ argument, \.\. \}, Term::Lambda \{ body, \.\. \}\) => \{\s*(budget\.consume\(\)\?;\s*current = substitute\(arena, \w+, \w+\);)\s*continue 'normalize;")
    fuel = unique_match(source,r"pub\(crate\) fn consume\(&mut self\) -> Result<\(\), CoreError> (\{.*?^    \})")
    selector = unique_match(source,r"fn weak_head_focus\(node: &Term\).*?(\{.*?^\})")
    if "Term::Pi" in selector or len(re.findall(r"_ => None,", selector)) != 1:
        raise ValueError("Expected Pi to use the terminal no-focus rule")
    terminal = unique_match(source,r"current = replace_head_focus\(arena, parent, slot, current\);\s*\}\s*(return Ok\(current\);)")
    for key, value in (("FOCUS",focus.replace("Term::","ENode::")), ("PUSH",push), ("POP",pop),
                       ("BETA",beta.replace("substitute(arena, ", "substitute(")),
                       ("CONSUME",fuel.replace("CoreError::", "Stop::")), ("RETURN",terminal)):
        template = replace_once(template, "@@" + key + "@@", value)
    return base + "\n" + template + "\n}\n"


def check_lean(lean,compiler,out):
    out=out.resolve()
    application_lean(lean,compiler,out)
    env=dict(os.environ,LEAN_PATH=str(out))
    subprocess.run([lean,"-DwarningAsError=true","-o",out/"Application.olean","Application.lean"],
                   cwd=HERE.parent/"application_typed",env=env,capture_output=True,check=True)
    def run(file):
        proof=subprocess.run([lean,"-DwarningAsError=true",file],env=env,capture_output=True,encoding="utf8")
        report=proof.stdout+proof.stderr
        (out/(file.stem+".log")).write_text(report,encoding="utf8")
        return proof.returncode,report
    source=HERE/"TypedBeta.lean"
    rc,report=run(source)
    if rc:
        raise RuntimeError(report)
    for name,deps in (("preservation","[propext, Quot.sound]"),("under_frames","[propext]"),
                      ("encode_fill",None),("fillTree_push",None),("distinct_frame_order",None),
                      ("contextual_beta","[propext, Quot.sound]"), ("computed_function_head","[propext]")):
        end="depends on axioms: "+deps if deps else "does not depend on any axioms"
        if f"'Omega.TypedBeta.{name}' {end}" not in report.splitlines():
            raise ValueError(f"Unexpected axiom report for {name}:\n{report}")
    reversed_stack=out/"ReversedStack.lean"
    reversed_stack.write_text(replace_once(source.read_text(encoding="utf8"),
        "fillTree [b,a] f =", "fillTree [a,b] f ="),encoding="utf8")
    rc,report=run(reversed_stack)
    if not rc or "error:" not in report or "distinct_frame_order' depends on axioms: [sorryAx]" not in report:
        raise ValueError(f"Expected the reversed stack example to fail:\n{report}")


def check(lean,verus,compiler,out):
    if VERSION not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError(f"expected Verus {VERSION}")
    source=source_at(compiler)
    code=annotated(compiler,source)
    verify_case(verus,out,"typed_beta",code)
    for name,before,after,diagnostic in (
            ("wrong_argument","current = substitute(arena, body, argument);",
             "current = substitute(arena, body, body);","precondition not satisfied"),
            ("wrong_frame","frames.push((current, slot));","frames.push((child, slot));",
             "invariant not satisfied at end of loop body")):
        verify_case(verus,out,name,annotated(compiler,replace_once(source,before,after)),diagnostic)
    for name,before,after in (
            ("free_beta","budget.consume()?;",""),
            ("drop_ready","return Ok(Observed::Beta{current,frames,domain,body,argument});","return Ok(Observed::Boundary);")):
        verify_case(verus,out,name,replace_once(code,before,after),"postcondition not satisfied")
    check_lean(lean,compiler,out)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",default="verus")
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--out",type=Path,default=ROOT/".out/typed-beta")
    args=parser.parse_args()
    check(args.lean,args.verus,ROOT/".omega",args.out)
