"""Instantiate the production remap worklist with scope-indexed de Bruijn shifting."""
import argparse
from pathlib import Path
import re
import subprocess

from soundness.levels.check_rust import ROOT, VERUS, replace_once, unique_match
from soundness.remapping.check import annotated as worklist
from soundness.remap_leaves.check import extracted as branches
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
KERNEL = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical")


def annotated(compiler):
    code = worklist(compiler)
    src = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    leaf = branches(compiler)
    start = code.index("// Each run fixes")
    end = code.index("// Execute the remaining")
    code = code.replace("Seq::<int>::empty()", "Seq::<Tree>::empty()")
    tree = (HERE / "tree.rs.in").read_text(encoding="utf8")
    code = code[:start] + "@@TREE@@\n" + code[end:]
    # Specialize every mathematical value in the existing worklist invariant.
    # Sequence indices and bounds remain integers.
    code = code.replace("Seq<int>", "Seq<Tree>").replace("goal:int", "goal:Tree").replace("g:int", "g:Tree")
    first = code.index("#[verifier::external_body]\nfn preserves")
    last = code.index("#[verifier::external_body]\nfn rebuild", first)
    code = code[:first] + "@@ARENA@@\n" + code[last:]
    # Thread the run's shift amount through the invariants and the operations
    # that use it. The unmodified cost argument still measures termination.
    names = ("wanted","parts","completes","entered","start_finish","cache_ok","record","preserves","leaf","child_scope","remap")
    for name in names:
        code = re.sub(r"(?<!fn )\b" + name + r"\(", name + "(shift_amount,", code)
        code = code.replace("fn " + name + "(", "fn " + name + "(shift_amount:u32,")
    code = replace_once(code, "requires compositional(),", "requires arena_shape(),fits(meaning(root),scope as nat,shift_amount as nat),")
    code = replace_once(code, "ensures r matches Ok(out) ==> meaning(out)==wanted(shift_amount,root,scope)",
                        "ensures r matches Ok(out) && meaning(out)==wanted(shift_amount,root,scope)")
    code = replace_once(code, "invariant hash_map_inv(&mapped),", "invariant safe_work(pending@,shift_amount),hash_map_inv(&mapped),")
    code = replace_once(code, "proof {push_cost(pending@,work,cost);}",
        "proof {push_cost(pending@,work,cost);safe_pop(pending@,work,shift_amount);}")
    code = replace_once(code, "pending.push(Work::Finish",
        "proof {safe_push(pending@,Work::Finish{term,scope},shift_amount);}\n                    pending.push(Work::Finish")
    code = replace_once(code, "invariant n<=slots.len(),\n                            completes(",
        "invariant n<=slots.len(),safe_work(pending@,shift_amount),\n                            completes(")
    code = replace_once(code, "let (child,binders)=slots[n];",
        "let (child,binders)=slots[n];\n                        proof {child_fits(shift_amount,term,scope,n as int);}")
    code = replace_once(code, "pending.push(Work::Enter{term:child,scope:d});",
        "proof {safe_push(pending@,Work::Enter{term:child,scope:d},shift_amount);}\n                        pending.push(Work::Enter{term:child,scope:d});")
    code = replace_once(code, "let result=if changed", "proof {compose(shift_amount,term,scope);}\n                let result=if changed")
    code = replace_once(code, "@@TREE@@", tree)

    arena = (HERE / "arena.rs.in").read_text(encoding="utf8")
    for name, actual in {
        "REMAPPING": unique_match(leaf, r"^(enum Remapping<'a> \{.*?^\})"),
        "THRESHOLD": unique_match(src, r"\.required_bindings\(term\)\s*\.is_some_and\(\|required\| ([^\n]+)\),"),
        "SHIFT_ARM": unique_match(leaf, r"^            (\(Self::Shift \{ amount \}, Term::Variable\(index\)\).*?\n\s*\})\n\s*\(Self::Substitute"),
        "FALLBACK": unique_match(leaf,r"^            (_ => Ok\(term\),)"),
        "CHILD": unique_match(src,r"fn child_scope\(self, scope: u32, binders: u32\) -> u32 (\{.*?^    \})"),
    }.items():
        arena = replace_once(arena,"@@"+name+"@@",actual)
    code = replace_once(code,"@@ARENA@@",arena)
    shift = unique_match(src,r"pub fn shift\(arena: &mut TermArena, term: TermHandle, cutoff: u32, amount: u32\) -> TermHandle (\{.*?^\})")
    shift = replace_once(shift,"return term;", "proof {zero_shift(meaning(term),cutoff as nat);}\n        return term;")
    shift = replace_once(shift,"remap(arena, term, cutoff, Remapping::Shift { amount })",
                         "proof {shape_rank();}\n    remap(amount,term,cutoff,Ghost(costs()))")
    wrapper = """fn shift(term:TermHandle,cutoff:u32,amount:u32)->(out:TermHandle)
        requires arena_shape(),obeys_key_model::<Key>(),
            amount==0 || fits(meaning(term),cutoff as nat,amount as nat),
        ensures meaning(out)==lift(meaning(term),cutoff as nat,amount as nat),
    """ + shift
    rank = (HERE / "rank.rs.in").read_text(encoding="utf8")
    return code.rstrip()[:-1] + rank + "\n" + wrapper + "\n}\n"


def check(verus,compiler,out):
    version = subprocess.check_output([verus,"--version"],text=True)
    if f"Version: {VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {VERUS}")
    code = annotated(compiler)
    verify_case(verus, out, "shift", code)
    controls = (
        ("cutoff_equality", "if *index >= scope", "if *index > scope",
         "postcondition not satisfied"),
        ("dropped_binder", "let d=child_scope(shift_amount,scope, binders);",
         "let d=child_scope(shift_amount,scope, 0);", "precondition not satisfied"),
        ("premature_reuse", "if required <= scope",
         "if required <= scope.saturating_add(1)", "precondition not satisfied"),
        ("discard_rebuild", "if changed {rebuild(term,kids)}", "if changed {term}",
         "assertion failed"),
        ("unbounded_shift", "amount==0 || fits(meaning(term),cutoff as nat,amount as nat)",
         "true", "precondition not satisfied"),
    )
    for name, before, after, diagnosis in controls:
        verify_case(verus, out, name, replace_once(code, before, after), diagnosis)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",default="verus")
    parser.add_argument("--out",type=Path,default=ROOT / ".out/term-shift")
    args=parser.parse_args()
    check(args.verus,ROOT / ".omega",args.out)
