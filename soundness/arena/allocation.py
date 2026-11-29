"""Check the complete readback of an inserted term and both of its Rust summaries."""

from pathlib import Path

from soundness.arena import row_summaries
from soundness.arena.insert_source import parse
from soundness.arena_tree.check import model as arena_model
from soundness.levels.check_rust import replace_once, reviewed_source
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def model(compiler):
    folds = row_summaries.fragment(compiler)
    folds = replace_once(folds, "fn row_bound(&self,row:&Term)->Option<u32> {",
                         "fn row_bound(&self,row:&Term)->(r:Option<u32>) ensures r==self.insert_bound(row) {")
    folds = replace_once(folds, "for i in 0..children.len() {\n            let (child,binders)",
                         "for i in iter:0..children.len() invariant "
                         "self.insert_bound(row)==self.fold_bounds(children@,i as int,required), {\n            let (child,binders)")
    folds = replace_once(folds, "fn row_parameters(&self,row:&Term)->Option<bool> {",
                         "#[verifier::loop_isolation(false)]\n    fn row_parameters(&self,row:&Term)->(r:Option<bool>) ensures r==self.insert_flag(row) {")
    folds = replace_once(folds, "for i in 0..levels.len() {",
                         "for i in iter:0..levels.len() invariant "
                         "forall|j:int| 0<=j<i ==> #[trigger] scoped(&levels@[j],0), {")
    folds = replace_once(folds, "parameter_arity(Ghost(0))>0 {return Some(true);}",
                         "parameter_arity(Ghost(0))>0 {assert(!scoped(&levels@[i as int],0)); return Some(true);}")
    folds = replace_once(folds, "for i in 0..children.len() {\n                    let (child,_)",
                         "for i in iter:0..children.len() invariant self.insert_flag(row)=="
                         "self.fold_flags(children@,i as int,has), {\n                    let (child,_)")
    wrapper = (HERE / "allocation.rs.in").read_text(encoding="utf8")
    return arena_model(compiler) + folds + replace_once(wrapper, "@@INSERT_CALLS@@", parse(reviewed_source(compiler)).calls)


def check_composition(source, out):
    storage = "let handle = self.terms.insert(term);"
    flag = "let has_level_params = match &term {"
    pair = "self.binding_requirements[slot] = match (required, has_level_params)"
    for name, old, new, stage in (
        ("unexpected_write_between_folds", flag, "self.binding_requirements.clear();\n        " + flag,
         "row_parameters"),
        ("rebound_summary_before_insert", storage, "let required = Some(0);\n        " + storage, "store"),
        ("different_inserted_operand", storage, "let handle = self.terms.insert(Term::Empty);", "store"),
        ("different_stored_summary", pair, pair.replace("(required,", "(Some(0),"), "store"),
    ):
        changed = replace_once(source, old, new)
        try:
            parse(changed)
        except ValueError as error:
            if str(error) != f"Unreviewed TermArena::insert {stage}":
                raise
            (out / (name + ".log")).write_text(str(error) + "\n", encoding="utf8")
        else:
            raise ValueError(f"The insertion source projection accepted {name}")


def check(verus, compiler, out):
    code = model(compiler)
    verify_case(verus, out, "allocation", code)
    check_composition(reviewed_source(compiler), out)
    for name, old, new, function, reason in (
        ("stale_generation_reads_new_row", "if q==h {Some(term)}", "if q.arena_index==h.arena_index {Some(term)}",
         "TermArena::insert_row", "postcondition not satisfied"),
        ("unavailable_flag_keeps_bound", "(Some(d),Some(f))=>Some((h.generation,d,f)), _=>None",
         "(Some(d),Some(f))=>Some((h.generation,d,f)), (Some(d),None)=>Some((h.generation,d,false)), _=>None",
         "TermArena::insert_row", "postcondition not satisfied"),
        ("ignore_child_binders", "saturating_sub(binders)", "saturating_sub(0)",
         "TermArena::row_bound", "invariant not satisfied"),
        ("force_unused_parameter_lookup", "has || self.has_level_params(child)?", "self.has_level_params(child)? || has",
         "TermArena::row_parameters", "postcondition not satisfied"),
    ):
        verify_case(verus, out, name, replace_once(code, old, new), reason, function=function)
