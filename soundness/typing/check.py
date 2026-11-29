"""Verify the production infer_leaf_type dispatch against the declarative leaf judgment."""

import argparse
from pathlib import Path
import re
import subprocess

from soundness.binders import check_level
from soundness.levels.check_rust import VERUS, replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
KERNEL = check_level.KERNEL


def annotated(compiler):
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    signature = (compiler / KERNEL / "signature.rs").read_text(encoding="utf8")
    type_enum = unique_match(term, r"(pub enum Term \{.*?^\})").replace("    #[default]\n", "")
    sort_enum = unique_match(term, r"(pub enum Sort \{.*?^\})")
    body = unique_match(typing, r"fn infer_leaf_type\([^)]*\) -> Result<TermHandle, CoreError> (\{.*?^\})")
    dispatch = unique_match(typing, r"pub fn infer_type\([^)]*\) -> Result<TermHandle, CoreError> \{(.*?)^\}")
    constructors = unique_match(body, r"(Term::Pi \{ \.\. \}.*?Term::IdElim \{ \.\. \}) => unreachable!")
    arm_pattern = r"Term::(\w+) \{ \.\. \}"
    if (re.findall(arm_pattern, dispatch) != re.findall(arm_pattern, constructors)
            or "node => infer_leaf_type(arena, context, node)" not in dispatch):
        raise ValueError("leaf/nonleaf routing changed")
    if typing.count("node => infer_leaf_type(arena, &context, node)?") != 1:
        raise ValueError("constructor traversal's leaf dispatch changed")
    body = replace_once(body, 'unreachable!("constructor inference owns these nodes")', "unreachable!()")
    body = replace_once(body, "for level in &levels {", """for level in it: &levels
                invariant forall|j:int| 0 <= j < it.index@ ==> scoped(&levels@[j],context.level_arity),
            {""")
    scope = check_level.annotated(compiler)
    scope = replace_once(scope, "pub enum CoreError {", """pub enum CoreError {
        DummyTerm, LevelOverflow, UnboundVariable { index:u32, context_depth:usize },
        UnknownDeclaration { declaration:u32, signature_len:usize },
        DeclarationArityMismatch { declaration:u32, expected:u32, supplied:usize },""")
    scope = replace_once(scope, "Ok(()) => true,", "Ok(()) => true, _ => false,")
    successor = unique_match(term, r"pub fn successor\(self\) -> Option<Level> \{(.*?)^        \}")
    successor = replace_once(successor, ".map(Level::Constant)",
        ".map(|n:u32| -> (r:Level) ensures r == Level::Constant(n), { Level::Constant(n) })")
    model = (HERE / "leaves.rs.in").read_text(encoding="utf8")
    position_spec = unique_match((HERE.parent / "context/lookup.rs.in").read_text(encoding="utf8"),
                                 r"(fn binding_position\(.*?@@POSITION@@)")
    position = unique_match(typing, r"^fn binding_position\(depth: usize, index: u32\) -> Option<\(usize, u32\)> (\{.*?^\})")
    for name, code in {
        "TERM": type_enum, "SORT": sort_enum, "BODY": body,
        "SORT_LEVEL": unique_match(term, r"pub fn level\(&self\) -> Level \{(.*?)^    \}"),
        "SUCCESSOR": successor,
        "SIGNATURE_GET": unique_match(signature, r"pub fn get\(&self, index: u32\) -> Option<&Declaration> \{(.*?)^    \}"),
        "BINDING_POSITION": replace_once(position_spec, "@@POSITION@@", position),
        "LOOKUP": unique_match(typing, r"pub fn lookup\(&self, arena: &mut TermArena, index: u32\) -> Option<TermHandle> (\{.*?^    \})"),
        "CONTEXT_ARITY": unique_match(typing, r"pub fn level_arity\(&self\) -> u32 \{([^{}]*)\}"),
        "CONTEXT_SIGNATURE": unique_match(typing, r"pub fn signature\(&self\) -> &Signature \{([^{}]*)\}"),
        "CONTEXT_DEPTH": unique_match(typing, r"pub fn len\(&self\) -> usize \{([^{}]*)\}"),
        "SIGNATURE_LEN": unique_match(signature, r"pub fn len\(&self\) -> usize \{([^{}]*)\}"),
    }.items():
        model = replace_once(model, "@@" + name + "@@", code)
    if "@@" in model:
        raise ValueError("a template placeholder remains")
    return scope + "\n" + model.replace("use vstd::prelude::*;", "", 1)


def check(verus, compiler, out):
    pin = (HERE.parents[1] / "omega-revision").read_text().strip()
    head = subprocess.check_output(["git", "-C", compiler, "rev-parse", "HEAD"], text=True).strip()
    if head != pin:
        raise ValueError(f"expected the Omega pin {pin}, found {head}")
    subprocess.run(["git", "-C", compiler, "diff", "--quiet", "HEAD", "--",
                    *(KERNEL / name for name in ("typing.rs", "term.rs", "signature.rs"))], check=True)
    version = subprocess.check_output([verus, "--version"], encoding="utf8")
    if f"Version: {VERUS}" not in [s.strip() for s in version.splitlines()]:
        raise ValueError(f"expected Verus {VERUS}")
    model = annotated(compiler)
    verify_case(verus, out, "infer_leaf_type", model)
    controls = [
        ("admit_dummy", "Term::Dummy => Err(CoreError::DummyTerm),",
         "Term::Dummy => Ok(arena.insert(Term::Two)),", "postcondition not satisfied"),
        ("wrong_boolean_type", "Term::TwoZero | Term::TwoOne => Ok(arena.insert(Term::Two)),",
         "Term::TwoZero | Term::TwoOne => Ok(arena.insert(Term::Sort(Sort::Type(Level::Constant(0))))),",
         "postcondition not satisfied"),
        ("empty_in_type", "Term::Empty => Ok(arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))))),",
         "Term::Empty => Ok(arena.insert(Term::Sort(Sort::Type(Level::Constant(0))))),", "postcondition not satisfied"),
        ("omit_sort_scope", "check_level(context.level_arity(), &sort.level())?;", "", "postcondition not satisfied"),
        ("wrong_variable", ".lookup(arena, index)", ".lookup(arena, 0)", "postcondition not satisfied"),
        ("wrong_declaration", "signature.get(index)", "signature.get(0)", "postcondition not satisfied"),
        ("skip_arity", "if levels.len() != declaration.level_arity as usize", "if false", "postcondition not satisfied"),
        ("omit_argument_scope", "check_level(context.level_arity(), level)?;", "", "invariant not satisfied"),
        ("wrong_declared_type", "instantiate_levels(arena, declaration.ty, &levels)",
         "instantiate_levels(arena, 0, &levels)", "postcondition not satisfied"),
    ]
    for name, old, new, failure in controls:
        verify_case(verus, out, name, replace_once(model, old, new), failure)
    print(f"Rust leaf inference proved; {len(controls)} changes to the rules were refused.", flush=True)


if __name__ == "__main__":
    root = HERE.parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--out", type=Path, default=root / ".out" / "typing")
    args = parser.parse_args()
    check(args.verus, root / ".omega", args.out)
