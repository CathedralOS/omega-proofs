"""Check the constructor parser against a telescope indexed by its original type."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from soundness.closure.check_rust import exact, unique
from soundness.inductive.check import (
    RUST,
    TERM,
    TERM_BLOB,
    fields,
    replace,
    term_children,
)
from soundness.iota_hypothesis.check import source_at
from soundness.verus_run import verify_case


def generate(src):
    # Preserve the exact field and result-head implementations already verified by
    # the positivity proof. Give their context slot an ordered signature and scope.
    parent = fields(src).rstrip()[:-1]
    parent = replace(parent, "struct Context {}", "")
    parent = re.sub(
        r"impl Context \{.*?^\}",
        lambda _: (HERE / "Context.rs.in").read_text(),
        parent,
        count=1,
        flags=re.MULTILINE | re.DOTALL,
    )
    # The earlier positivity proof uses one normal-form relation. Index that
    # relation by this run’s signature and prove every call has that signature.
    parent = replace(
        parent,
        "uninterp spec fn normal(h:H)->H;",
        "uninterp spec fn ambient()->Sig;\nuninterp spec fn normal(h:H)->H;",
    )
    parent = replace(parent, "_:&mut Arena,_:u64,h:H", "_:&mut Arena,signature:Sig,h:H")
    parent = replace(
        parent,
        "ensures r is Ok ==> r->Ok_0==normal(h)",
        "requires signature==ambient()\n    ensures r is Ok ==> r->Ok_0==normal(h)",
    )
    for function, current in (
        ("check_inductive_head", "signature"),
        ("check_field", "ctx.sg"),
        ("append_field", "ctx.sg"),
    ):
        start = parent.index("fn " + function + "(")
        pre = parent.index("    requires ", start) + len("    requires ")
        parent = parent[:pre] + current + "==ambient(), " + parent[pre:]
    parent = replace(
        parent,
        "invariant p<=num_params,num_params<=args.len()",
        "invariant signature==ambient(),p<=num_params,num_params<=args.len()",
    )
    parent = replace(
        parent,
        "invariant base+num_mutual<=u32::MAX,sizes(index_counts@,num_mutual,np),inductive_levels.len()==num_mutual,",
        "invariant field_ctx.sg==ambient(),base+num_mutual<=u32::MAX,sizes(index_counts@,num_mutual,np),inductive_levels.len()==num_mutual,",
    )
    parent = replace(
        parent,
        "arena:&mut Arena,signature:u64,term:H",
        "arena:&mut Arena,signature:Sig,term:H",
    )
    parent = replace(
        parent,
        "enum CoreError {WrongHead,",
        "enum CoreError {InvalidConstructorReturnType,WrongHead,",
    )
    # The outer iterator is projected below. These assertions tie its single-item
    # body to the checked block and the exact slot passed into the type builder.
    block = unique(
        src,
        r"pub\(crate\) fn check_inductive_block\(.*?-> Result<usize, SignatureCheckError> \{(.*?)^\}",
    )
    before, ctor, after = unique(
        block,
        r"(.*?)// 3\. Validate each constructor(.*?)// 4\. Compute canonical recursor types(.*)",
    )
    exact(
        before,
        "let index_counts: Vec<usize> = all_index_types.iter().map(Vec::len).collect();",
    )
    exact(
        ctor,
        "for c in 0..nc { let ctor_pos = position + nm + c; let ctor_decl = &declarations[ctor_pos];",
    )
    exact(
        ctor,
        "if constructor_index != c as u32 || inductive < base || inductive >= base.saturating_add(num_mutual) || ctor_decl.body.is_some() || ctor_decl.level_arity != level_arity",
    )
    exact(ctor, "let target_m = (inductive - base) as usize;")
    exact(
        ctor,
        "})() .map_err(|error| SignatureCheckError { declaration: ctor_pos, error, })?; parsed_ctors.push(parsed);",
    )
    exact(
        after,
        "build_recursor_type(arena,base,m,level_arity,&param_types,&all_index_types,&parsed_ctors,)",
    )
    target_level, body = unique(
        ctor,
        r"(let target_level = .*?;)\s*let parsed = \(\|\| \{(.*?)\n        \}\)\(\)",
    )
    body = re.sub(r"//[^\n]*", "", body)
    start, param, empty, head, out, sort, _, step = unique(
        body,
        r"^\s*(let mut ctx = .*?)\s*for &expected_param in &param_types \{(.*?)\n            \}\s*(let mut field_types = .*?;)\s*loop \{\s*(let head = .*?let Term::Pi \{ domain, codomain \} = arena.get\(head\) else \{)(.*?)\n                \};\s*(let field_sort = .*?\n                \})\s*(let field_index = .*?)field_types.push\(domain\);\s*(ctx = .*?current = .*?;)\s*\}\s*$",
    )
    start = start.replace("signature.clone()", "signature")
    param = (
        param.replace("Term::Pi", "Form::Pi")
        .replace(
            "arena.insert(Term::Sort(param_sort))", "insert_sort(arena,param_sort)"
        )
        .replace("&|_| false", "false")
        .replace("&|_| true", "true")
    )
    out = out.replace("&index_counts,", "index_counts,")
    # make both production vector element types explicit for Verus loop invariants
    empty = empty.replace("field_types =", "field_types:Vec<H> =").replace(
        "recursive_fields =", "recursive_fields:Vec<RecursiveFieldSpec> ="
    )
    template = (HERE / "Parse.rs.in").read_text(encoding="utf8")
    for k, v in {
        "TARGET_LEVEL": target_level,
        "BEGIN": start,
        "PARAMETER": param,
        "EMPTY": empty,
        "FIELD_HEAD": head.replace("Term::Pi", "Form::Pi"),
        "OUTPUT": out,
        "FIELD_SORT": sort,
        "STEP": step,
    }.items():
        template = replace(template, "@@" + k + "@@", v)
    sig_push = unique(
        before, r"// 2\..*?for m in 0\.\.nm \{\s*(signature.push\(.*?;)\s*\}\s*$"
    )
    ctor_list, header = unique(
        ctor,
        r"(let mut parsed_ctors = .*?;)\s*for c in 0\.\.nc \{\s*(let ctor_pos = .*?let target_m = .*?;)\s*let target_level",
    )
    header = re.sub(
        r"SignatureCheckError \{\s*declaration: ctor_pos,\s*error: CoreError::InvalidInductiveDeclaration,\s*\}",
        "CoreError::WrongHead",
        header,
    )
    publish = unique(ctor, r"\}\)\?;\s*(parsed_ctors.push\(.*?;)\s*\}\s*$")
    outer = (HERE / "Block.rs.in").read_text(encoding="utf8")
    for k, v in {
        "SIG_PUSH": sig_push,
        "CTOR_LIST": ctor_list,
        "HEADER": header,
        "PUBLISH": publish,
    }.items():
        outer = replace(outer, "@@" + k + "@@", v)
    return parent + template + outer + "\n}\n"


# A mutation applies only within the inspected constructor section.
CONTROLS = (
    (
        "wrong_family_signature",
        "signature.push(declarations[position + m].clone());",
        "signature.push(declarations[position].clone());",
        "signature.rows@",
    ),
    (
        "unchecked_constructor_type",
        "infer_sort(arena, &ctx, ctor_decl.ty, budget)?;",
        "infer_sort(arena, &ctx, 0, budget)?;",
        "sorted(signature,level_arity,Seq::empty(),ctor_decl.ty)",
    ),
    (
        "wrong_parameter_scope",
        "ctx = ctx.extend(expected_param);",
        "ctx = ctx.extend(codomain);",
        "ctx.domains@==param_types@.take",
    ),
    ("accept_unequal_parameter", "if !same {", "if false && !same {", "parameter_ok("),
    ("retain_parameter", "&|_| false,", "&|_| true,", "parameter_ok("),
    (
        "wrong_field_type",
        "let field_sort = infer_sort(arena, &ctx, domain, budget)?;",
        "let field_sort = infer_sort(arena, &ctx, current, budget)?;",
        "field_ok(",
    ),
    (
        "omit_field_level",
        "if !level_leq(&field_sort.level(), target_level) {",
        "if false && !level_leq(&field_sort.level(), target_level) {",
        "field_ok(",
    ),
    ("unbound_result_target", "Some(target_m),", "None,", "parsed_ok("),
    (
        "erase_output_indices",
        "                        output_indices,",
        "                        output_indices: Vec::new(),",
        "parsed_ok(",
    ),
    (
        "wrong_record_ordinal",
        "let field_index = field_types.len();",
        "let field_index = 0;",
        "rs[old_records.len() as int].field_index==i",
    ),
)


def check(verus, compiler, out):
    src = source_at(compiler)
    if "0.2026.11.22.1ce6a59" not in subprocess.check_output(
        [verus, "--version"], text=True
    ):
        raise ValueError("Unexpected Verus version")
    if (
        subprocess.check_output(
            ["git", "-C", compiler, "hash-object", "--path", TERM, TERM], text=True
        ).strip()
        != TERM_BLOB
    ):
        raise ValueError("Unexpected term layout")
    term_children((compiler / TERM).read_text(encoding="utf8"))
    # Relate the projected signature and scope values to Rust's append-only
    # operations; earlier constructor/recursor metadata are inherited on clone.
    for name, blob, fragments in (
        (
            "typing.rs",
            "99ef6a0c808e3b5e069b835c683835b50e700ef7",
            (
                "pub fn with_level_arity(level_arity: u32) -> Self {Self {bindings: Vec::new(),level_arity,signature: Signature::new(),}}",
                "pub fn with_signature(&self, signature: Signature) -> Context {Context {bindings: self.bindings.clone(),level_arity: self.level_arity,signature,}}",
                "pub fn extend(&self, domain: TermHandle) -> Context {let mut bindings = self.bindings.clone();bindings.push(domain);Context {bindings,level_arity: self.level_arity,signature: self.signature.clone(),}}",
            ),
        ),
        (
            "signature.rs",
            "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1",
            (
                "pub(crate) fn push(&mut self, declaration: Declaration) { Rc::make_mut(&mut self.declarations).push(declaration); }",
            ),
        ),
    ):
        path = RUST.replace("inductive.rs", name)
        if (
            subprocess.check_output(
                ["git", "-C", compiler, "hash-object", "--path", path, path], text=True
            ).strip()
            != blob
        ):
            raise ValueError(f"Unexpected {name}")
        implementation = (compiler / path).read_text(encoding="utf8")
        for fragment in fragments:
            exact(implementation, fragment)
    verify_case(verus, out, "parse", generate(src))
    before, body = src.split("// 2. Tentatively add all", 1)
    body, after = body.split("// 4. Compute canonical", 1)
    for name, old, new, reason in CONTROLS:
        mutated = (
            before
            + "// 2. Tentatively add all"
            + replace(body, old, new)
            + "// 4. Compute canonical"
            + after
        )
        verify_case(verus, out, name, generate(mutated), reason)
    print(
        f"Verified constructor admission and its ordered parsed roster. Rejected {len(CONTROLS)} controls."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", required=True, type=Path)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/iota-parsing")
    args = parser.parse_args()
    check(args.verus, ROOT / ".omega", args.out)
