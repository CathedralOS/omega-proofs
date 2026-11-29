"""Check ordinary atomic declaration formation inside the concrete certificate receiver."""
from pathlib import Path
import re

from soundness.application.check import change, one
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
KERNEL = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical")


def compact(source):
    return re.sub(r"\s+", "", source)


def include_source(compiler):
    signature = (compiler / KERNEL / "signature.rs").read_text(encoding="utf8")
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    body = one(signature, r"fn check_from\(.*?Result<Signature, SignatureCheckError> \{(.*?)^\}")
    ordinary = one(body, r"DeclarationKind::Ordinary => \{(.*?)^            \}")
    if compact(ordinary) != compact("""
        let formed = {
            let context = Context::with_level_arity(declaration.level_arity)
                .with_signature(signature.clone());
            (|| {
                infer_sort(arena, &context, declaration.ty, budget)?;
                if let Some(body) = declaration.body {
                    check_type(arena, &context, body, declaration.ty, budget)?;
                }
                Ok::<_, CoreError>(())
            })()
        };
        formed.map_err(|error| SignatureCheckError { declaration: position, error, })?;
        signature.push(declaration.clone()); position += 1;
    """):
        raise ValueError("Review the ordinary declaration prefix, formation calls and insertion order")
    for source, fragment in (
        (body, "while position < declarations.len() { let declaration = &declarations[position]; match declaration.kind {"),
        (body, "Ok(signature)"),
        (signature, "check_from(arena, Signature::new(), declarations, 0, budget)"),
        (signature, "pub(crate) fn push(&mut self, declaration: Declaration) { Rc::make_mut(&mut self.declarations).push(declaration); }"),
        (typing, "let inferred = infer_type(arena, context, term, budget)?; inferred_sort(arena, context, term, inferred, budget)"),
        (typing, "node => infer_leaf_type(arena, context, node),"),
        (typing, "let head = weak_head_normalize(arena, context.signature(), inferred, budget)?; match arena.get(head) { Term::Sort(sort) => Ok(sort),"),
        (typing, "judgments::check(arena, context, term, expected, budget)"),
    ):
        if compact(source).count(compact(fragment)) != 1:
            raise ValueError(f"Review the declaration formation path: {fragment}")


def attach(receiver, compiler):
    include_source(compiler)
    start = receiver.index("#[verifier::external_body]\nfn check_signature")
    end = receiver.index("{unimplemented!()}", start) + len("{unimplemented!()}")
    base = receiver[start:end]
    abstract = change(base, "fn check_signature", "fn check_other_signature")
    abstract = change(abstract, "requires allocation_ready", "requires !atomic_signature(signatures(&old(arena).terms,sig@)),allocation_ready")
    receiver = change(receiver, base, abstract + "\n" + (HERE / "declarations.rs.in").read_text(encoding="utf8") + "\n")
    receiver = change(receiver, "uninterp spec fn formed_signature(sig:Seq<DeclView>)->bool;",
                      """uninterp spec fn other_formed_signature(sig:Seq<DeclView>)->bool;
spec fn formed_signature(sig:Seq<DeclView>)->bool {
    if atomic_signature(sig) {atomic_prefix_formed(sig,sig.len() as int)} else {other_formed_signature(sig)}
}""")
    # This lives inside the existing checked driver module and uses its actual
    # inference, normalization and concrete arena allocator.
    anchor = "pub(crate) fn certificate_check(storage:"
    return change(receiver, anchor, """pub(super) fn declaration_sort(storage:&mut Storage,origin:Ghost<Origin>,id:(u32,u32),t:Atom)->(r:Result<Atom,()>)
    requires stable(old(storage),origin@),world(old(storage)).contains_key(id),world(old(storage))[id]==t,
    ensures stable(final(storage),origin@), r matches Ok(s) ==> s is Universe && proves_atom(t,s),
{
    let inferred=infer_leaf(storage,origin,Handle{identity:id,row:t})?;
    formed_sort(inferred)
}
""" + anchor)


def check(verus, compiler, receiver, out):
    code = attach(receiver, compiler)
    verify_case(verus, out, "ordinary_atomic_receiver", code)
    check_controls(verus, compiler, code, out)


def check_controls(verus, compiler, code, out):
    for name, before, after, failure, function in (
        ("assume_declared_sort", "let sort=atomic_driver::declaration_sort(arena,Ghost(origin),d.ty,declared)?;",
         "let sort=Atom::Universe(false,0);", "assert(proves_atom(declared,sort))", "check_atomic_row"),
        ("ignore_definition_failure", "        verdict?;\n    }\n    Ok(())\n}",
         "        let _=verdict;\n    }\n    Ok(())\n}", "result.is_ok() ==> atomic_row_formed", "check_atomic_row"),
        ("wrong_declaration_arity", "let context=Context::with_level_arity(d.level_arity)",
         "let context=Context::with_level_arity(0)", "context.level_arity==d.level_arity", "check_signature"),
        ("current_row_in_prefix", ".with_signature(Signature{declarations:signature.declarations});",
         ".with_signature(Signature{declarations:Ghost(all.take(i+1))});", "context.sig@==prefix", "check_signature"),
    ):
        verify_case(verus, out, name, change(code, before, after), failure, function=function)
    observed = run_example(compiler, out, "ordinary_atomic_signature")
    (out / "compiled.log").write_text(observed, encoding="utf8")
    if "Ordinary atomic signatures: formed, wrong body, non-type, overflow." not in observed.splitlines():
        raise ValueError(observed)
