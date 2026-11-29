"""Verify the complete Rust check_level loop after adding ghost specifications."""
from pathlib import Path
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
KERNEL = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical")


def annotated(compiler):
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    level = unique_match(term, r"(pub enum Level \{[^}]+\})")
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf-8")
    body = unique_match(typing, r"fn check_level\(arity: u32, level: &Level\) -> Result<\(\), CoreError> (\{.*?\n\})")
    # Preserve the executable statements. The inserted clauses and proof
    # blocks are erased by Verus and introduce no executable branches.
    body = replace_once(body, "    loop {", """    loop
        invariant
            scoped(level, arity) == (scoped(current, arity) && stack_scoped(pending@, arity)),
        decreases size(current) + stack_size(pending@),
    {""")
    body = replace_once(body, "                pending.push(right);", """                let ghost old = pending@;
                pending.push(right);
                proof {
                    assert(pending@.drop_last() =~= old);
                    reveal_with_fuel(stack_scoped, 2);
                    reveal_with_fuel(stack_size, 2);
                }""")
    body = replace_once(body, "        match pending.pop() {", """        let ghost old = pending@;
        match pending.pop() {""")
    body = replace_once(body, "Some(next) => current = next,", """Some(next) => {
                proof {
                    assert(pending@ =~= old.drop_last());
                    reveal_with_fuel(stack_scoped, 2);
                    reveal_with_fuel(stack_size, 2);
                }
                current = next;
            },""")
    template = (HERE / "level_scope.rs.in").read_text(encoding="utf-8")
    return replace_once(replace_once(template, "@@LEVEL@@", level), "@@BODY@@", body)


def check(verus, compiler, out):
    model = annotated(compiler)
    verify_case(verus, out, "scope", model)
    verify_case(verus, out, "accept_binder_at_arity",
                replace_once(model, "if *index < arity", "if *index <= arity"), "postcondition not satisfied")
    verify_case(verus, out, "skip_right_subtree",
                replace_once(model, "pending.push(right);", "pending.push(left);"), "loop invariant not satisfied")


def check_summaries(verus, compiler, out):
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    insertion = unique_match(term, r"pub fn insert\(&mut self, term: Term\) -> TermHandle (\{.*?\n    \})")
    variable = unique_match(insertion, r"Term::Variable\(index\) => ([^,]+),")
    fold = unique_match(insertion, r"try_fold\(0u32, \|required, \(child, binders\)\| \{\s*(.*?)\s*\}\)")
    template = (HERE / "summary.rs.in").read_text(encoding="utf-8")
    for key, expr in [("@@VAR@@", variable), ("@@EDGE@@", fold)]:
        template = replace_once(template, key, expr)
    verify_case(verus, out, "summary", template)
    changed = replace_once(template, ".saturating_sub(binders)", ".saturating_sub(binders.saturating_add(1))")
    verify_case(verus, out, "excess_binder", changed, "postcondition not satisfied")
