"""Verify the universe parameter traversal and the kernel's two concrete callbacks."""
import argparse
from pathlib import Path
import subprocess

from soundness.levels.check_rust import ROOT, VERUS, replace_once, unique_match
from soundness.typing import check as leaf_check
from soundness.verus_run import verify_case


HERE = Path(__file__).resolve().parent
SOURCE = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/term.rs")


def annotated(compiler):
    s = (compiler / SOURCE).read_text(encoding="utf8")
    body = unique_match(s, r"fn map_parameters<E>\(\s*root: &Level,\s*parameter: &mut impl FnMut\(u32\) -> Result<Level, E>,\s*\) -> Result<Level, E> (\{.*?^    \})")
    work = unique_match(body, r"        (enum Work<'a> \{.*?^        \})")
    body = replace_once(body, work, "")
    body = replace_once(body, "while let Some(work) = pending.pop() {", """broadcast use push_cost;
        proof {
            let empty = Seq::empty();
            step(empty,values@,Work::Visit(root),f);
            assert(pending@ =~= empty.push(Work::Visit(root)));
            if let Ok(x) = mapped(root,f) {assert(values@.push(x) =~= seq![x]);}
        }
        loop
            invariant finish(pending@,values@,f) == Some(mapped(root,f)),
                forall|i:u32| parameter.requires((i,)),
                forall|i:u32,r:Result<Level,E>| #[trigger] parameter.ensures((i,),r) ==> r == f(i),
            ensures values@.len() == 1 && mapped(root,f) == Ok::<Level,E>(values@[0]),
            decreases remaining(pending@),
        {
            let ghost before = pending@;
            let Some(work) = pending.pop() else { break; };
            assert(before =~= pending@.push(work));
            let ghost ww = pending@;
            let ghost vv = values@;
            proof { step(ww,vv,work,f); push_cost(ww,work); }""")
    body = replace_once(body, "pending.push(Work::Successor);", """proof { visit_succ(ww,vv,inner,f); }
                        pending.push(Work::Successor);""")
    body = replace_once(body, "pending.push(Work::Maximum);", """proof { visit_max(ww,vv,left,right,f); }
                        pending.push(Work::Maximum);""")
    body = replace_once(body, "pending.push(Work::Visit(inner));", """pending.push(Work::Visit(inner));
                        proof { push_cost(ww,Work::Successor); push_cost(ww.push(Work::Successor),Work::Visit(inner)); }""")
    body = replace_once(body, "pending.push(Work::Visit(left));", """pending.push(Work::Visit(left));
                        proof {
                            push_cost(ww,Work::Maximum);
                            push_cost(ww.push(Work::Maximum),Work::Visit(right));
                            push_cost(ww.push(Work::Maximum).push(Work::Visit(right)),Work::Visit(left));
                        }""")
    body = replace_once(body, "values.push(Level::Successor(Box::new(inner)));",
                        "assert(values@ =~= vv.drop_last());\n                    values.push(Level::Successor(Box::new(inner)));")
    body = replace_once(body, "let left = values.pop()", "assert(values@ =~= vv.drop_last());\n                    let left = values.pop()")
    body = replace_once(body, "values.push(Level::Maximum(Box::new(left), Box::new(right)));",
                        "assert(values@ =~= vv.drop_last().drop_last());\n                    values.push(Level::Maximum(Box::new(left), Box::new(right)));")
    clone = unique_match(s, r"impl Clone for Level \{\s*fn clone\(&self\) -> Self (\{.*?^        \})")
    clone = replace_once(clone, "map_parameters(self, &mut |index| {",
        """proof { copy_identity(self); }
            map_parameters(self, &|index:u32| -> (r:Result<Level,Infallible>)
                ensures r == identity()(index), {""")
    clone = replace_once(clone, "})", "}, Ghost(identity()))")
    sub = unique_match(s, r"fn instantiate_level\(level: &Level, arguments: &\[Level\]\) -> Result<Level, u32> (\{.*?^    \})")
    sub = replace_once(sub, "map_parameters(level, &mut |index| {",
        """map_parameters(level, &|index:u32| -> (r:Result<Level,u32>)
                ensures r == argument(arguments@,index), {""")
    sub = replace_once(sub, "})", "}, Ghost(|i:u32| argument(arguments@,i)))")
    template = (HERE / "traversal.rs.in").read_text(encoding="utf8")
    for name, code in {"LEVEL": unique_match(s, r"(pub enum Level \{.*?^\})"), "WORK": work,
                       "MAPPER": body, "CLONE": clone, "INSTANTIATE": sub}.items():
        template = replace_once(template, "@@" + name + "@@", code)
    return template


def check(verus, compiler, out):
    head = subprocess.check_output(["git", "-C", compiler, "rev-parse", "HEAD"], text=True).strip()
    if head != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("the selected Omega checkout differs from the repository pin")
    subprocess.run(["git", "-C", compiler, "diff", "--quiet", "HEAD", "--", str(SOURCE)], check=True)
    version = subprocess.check_output([verus, "--version"], encoding="utf8")
    if f"Version: {VERUS}" not in [s.strip() for s in version.splitlines()]:
        raise ValueError(f"expected Verus {VERUS}")
    model = annotated(compiler)
    verify_case(verus, out, "map_parameters", model)
    leaf = leaf_check.annotated(compiler)
    level = unique_match(model, r"(pub enum Level \{.*?^\})")
    leaf = replace_once(leaf,level,"")
    clone_stub = unique_match(leaf, r"(impl Clone for Level \{\s*#\[verifier::external_body\].*?^\})")
    leaf = replace_once(leaf,clone_stub,"")
    bridge = (HERE / "leaf_bridge.rs.in").read_text(encoding="utf-8")
    verify_case(verus, out, "leaf_with_checked_cloning", model + "\n" + leaf + "\n" + bridge)
    controls = [
        ("wrong_child", "pending.push(Work::Visit(right));", "pending.push(Work::Visit(left));",
         "invariant not satisfied at end of loop body"),
        ("swap_maximum", "values.push(Level::Maximum(Box::new(left), Box::new(right)));",
         "values.push(Level::Maximum(Box::new(right), Box::new(left)));", "invariant not satisfied"),
        ("wrong_parameter", "values.push(parameter(*index)?)", "values.push(parameter(0)?)", "postcondition not satisfied"),
        ("clone_constant", "Ok::<_, std::convert::Infallible>(Level::Parameter(index))",
         "Ok::<_, std::convert::Infallible>(Level::Constant(index))", "unable to prove post-condition of closure"),
        ("wrong_actual", "usize::try_from(index).unwrap_or(usize::MAX)", "usize::try_from(0u32).unwrap_or(usize::MAX)",
         "unable to prove post-condition of closure"),
        ("wrong_error_index", ".ok_or(index)", ".ok_or(0)", "unable to prove post-condition of closure"),
    ]
    for name, old, new, failure in controls:
        verify_case(verus, out, name, replace_once(model, old, new), failure)
    print("Universe cloning, substitution and the joint leaf proof passed; six mutations were refused.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default="verus")
    p.add_argument("--out", type=Path, default=ROOT / ".out/level-substitution")
    args = p.parse_args()
    check(args.verus, ROOT / ".omega", args.out)
