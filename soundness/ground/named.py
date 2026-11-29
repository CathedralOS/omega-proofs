"""Specialize the same checking, cache and conversion loop for one direct global witness."""
from pathlib import Path
import re
import subprocess

from soundness.application.check import change, one
from soundness.ground.declarations import KERNEL, compact
from soundness.ground.driver import restrict_match
from soundness.ground import definition_bodies
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def reviewed(compiler):
    # The remapping fast path and leaf default are additional source dependencies
    # of the named instance. Pin all dispatch arms, including those elided here.
    for name, digest in (
        ("substitution.rs", "32583cc7906d9acba8db65700d748d373631adf2"),
        ("typing.rs", "99ef6a0c808e3b5e069b835c683835b50e700ef7"),
        ("signature.rs", "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1"),
        ("term.rs", "7e6eba1ae313e134feae22aefa0662d68a3526f0"),
    ):
        path = (KERNEL / name).as_posix()
        found = subprocess.check_output(["git", "-C", compiler, "hash-object", "--path", path, path], text=True).strip()
        if found != digest:
            raise ValueError(f"Review named witness dependency {name}: {found}")
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    substitution = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    signature = (compiler / KERNEL / "signature.rs").read_text(encoding="utf8")
    case = one(typing, r"fn infer_leaf_type\(.*?Term::Constant \{\s*declaration: index,\s*levels,\s*\} => \{(.*?)^        \}")
    # Ground's match restriction checks literals. Check the added Constant
    # variant too before using its fall-through to infer_leaf_type.
    source_loop = one(re.sub(r"//[^\n]*", "", typing),
                      r"fn drive_in_context<'a>\(.*?-> Result<JudgmentValue, CoreError> \{(.*?)^    \}")
    def leaf_arm(pattern):
        if pattern == "node":
            return True
        if any(not (set(re.findall(r"Term::(\w+)", arm)) - {"Constant"})
               for arm in pattern.split("|")):
            raise ValueError(f"Review the inference arm for a named witness: {pattern}")
        return False
    restrict_match(source_loop, "match arena.get(term) {", leaf_arm)
    for source, text in (
        (case, "let signature = context.signature(); let Some(declaration) = signature.get(index) else {return Err(CoreError::UnknownDeclaration {declaration: index, signature_len: signature.len(),});};"),
        (case, "if levels.len() != declaration.level_arity as usize { return Err(CoreError::DeclarationArityMismatch { declaration: index,expected: declaration.level_arity,supplied: levels.len(),});}"),
        (case, "for level in &levels { check_level(context.level_arity(), level)?; } instantiate_levels(arena, declaration.ty, &levels).map_err("),
        (signature, "self.declarations.get(usize::try_from(index).ok()?)"),
        (substitution, "remap(arena, term, 0, Remapping::Levels { arguments })"),
        (substitution, "Self::Levels { .. } => arena.has_level_params(term) == Some(false)"),
        (substitution, "if operation.preserves(arena, root, scope) { return Ok(root); }"),
        (substitution, "let slots = arena.node(term).subterms(); if slots.is_empty() { let result = operation.leaf(arena, term, scope)?; mapped.insert((term, scope), result); values.push(result); }"),
        (substitution, "(Self::Levels { arguments }, Term::Sort(sort)) => { let old_level = sort.level(); if old_level.parameter_arity() == 0 { return Ok(term); }"),
        (substitution, "_ => Ok(term),"),
    ):
        if compact(source).count(compact(text)) != 1:
            raise ValueError(f"Review global inference and literal level instantiation: {text}")


def driver(receiver):
    start = receiver.index("mod atomic_driver {")
    program = receiver[start:]
    after = program.index("// Two physical handles")
    setup = program[after:program.index("type Storage=super::TermArena;")]
    setup = change(setup, "rows[h.identity]==h.row",
                   "rows[h.identity]==h.row && (match h.row {Atom::Named(id,_,_,_)=>id==h.identity,_=>true})")
    head = (HERE / "named_driver.rs.in").read_text(encoding="utf8").replace("@@TYPES@@", setup)
    body = program[program.index("// The keys are scope"):program.index("pub(super) fn declaration_sort")]
    body = change(body, "Atom::Empty => Ok(Atom::Universe(true,0)),", "Atom::Empty => Ok(Atom::Universe(true,0)),\nAtom::Named(..)=>Err(()),")
    begin = body.index("fn infer_leaf(")
    end = body.index("fn focus(", begin)
    body = body[:begin] + """fn infer_leaf(storage:&mut Storage,origin:Ghost<Origin>,h:Handle,sig:&[super::Declaration])->(r:Result<Handle,()>)
    requires stable(old(storage),origin@),backed(world(old(storage),origin@),h),sig@==origin@.signature,
    ensures stable(final(storage),origin@),preserves(world(old(storage),origin@),world(final(storage),origin@)),
        r matches Ok(ty) ==> proves_atom(h.row,ty.row) && backed(world(final(storage),origin@),ty),
{
    if let Atom::Named(_,index,ty,annotation)=h.row {
        let Some(d)=sig.get(index as usize) else {return Err(());};
        if d.level_arity!=0 {return Err(());}
        proof {
            if h.identity!=origin@.term {assert(!(lift(super::atom_of(super::tree_at(&storage.terms,h.identity)).unwrap()) is Named));}
            backed_type(storage,origin@);
        }
        // Concrete level instantiation returns this original handle on all
        // literal atoms, both on its metadata shortcut and at a leaf.
        let inferred=super::literal_instantiation(storage,d.ty,annotation)?;
        return Ok(Handle{identity:inferred,row:literal(annotation)});
    }
    store(storage,origin,infer_atom(h.row)?)
}
""" + body[end:]
    start = body.index("fn drive(")
    active = body[start:]
    active = re.sub(r"world\((old\(storage\)|final\(storage\)|storage)\)", r"world(\1,origin@)", active)
    active = change(active, "expected_input:Handle,cache:&mut Cache)", "expected_input:Handle,cache:&mut Cache,sig:&[super::Declaration])")
    active = change(active, "requires old(cache).valid(", "requires sig@==origin@.signature,old(cache).valid(")
    active = change(active, "requires sig@==origin@.signature,old(cache).valid(",
                    "requires !(expected_input.row is Named),sig@==origin@.signature,old(cache).valid(")
    active = active.replace("invariant stable(storage,origin@),cache.valid", "invariant sig@==origin@.signature,stable(storage,origin@),cache.valid")
    active = change(active, "infer_leaf(storage,origin,node)", "infer_leaf(storage,origin,node,sig)")
    body = body[:start] + active
    # A transparent global can reduce when normalized. Check that this
    # specialized driver only normalizes its inferred type and literal goal.
    body = change(body, "fn normal(term:Handle)->(r:Result<Handle,()>) ensures",
                  "fn normal(term:Handle)->(r:Result<Handle,()>) requires !(term.row is Named), ensures")
    body = change(body, "fn formed_sort(inferred:Handle)->(r:Result<Atom,()>)",
                  "fn formed_sort(inferred:Handle)->(r:Result<Atom,()>) requires !(inferred.row is Named),")
    body = change(body, "match work {Work::SharedSort(q)=>query_backed(rows@,q)},",
                  "match work {Work::SharedSort(q)=>query_backed(rows@,q) && !(q.terms.left.row is Named) && !(q.terms.right.row is Named)},")
    body = change(body, "ensures r==(left_atom==right_atom),",
                  "requires !(left_atom is Named && left_atom==right_atom), ensures r==(left_atom==right_atom),")
    body += (HERE / "named_check.rs.in").read_text(encoding="utf8")
    result = program[:program.index("use super::{Atom,proves_atom};")].replace("mod atomic_driver", "mod named_driver") + head + "\n" + body + "\n}\n}\n"
    return re.sub(r"(?<!super::)\bAtom\b", "Row", result).replace("proves_atom", "proves_row")


def attach(receiver, compiler):
    reviewed(compiler)
    named = driver(receiver)
    anchor = "pub(super) fn declaration_sort(storage:"
    receiver = change(receiver, anchor, """pub(super) fn allocate_value(s:&mut Storage,origin:Ghost<Origin>,row:Atom)->(r:Result<super::H,()>)
    requires stable(old(s),origin@),
    ensures stable(final(s),origin@),r matches Ok(k) ==> super::atom_of(super::tree_at(&final(s).terms,k))==Some(row),
{ let h=store(s,origin,row)?; Ok(h.identity) }
""" + anchor)
    receiver = change(receiver, "let result=crate::typing::check_certificate_context(\n        arena,",
                      "let result=selected_context(\n        &certificate,arena,")
    receiver = change(receiver, "let ghost typed=arena.terms;", """proof {
        transfer_fields(&start,&input,&shared,&certificate);
        keep_certificate(&shared,&arena.terms,&certificate);
        assert(signatures(&arena.terms,certificate.signature@)==view(&certificate,|h:H|tree_at(&arena.terms,h)).signature);
    }
    let ghost typed=arena.terms;""")
    anchor = """    match (atom_of(t),atom_of(ty)) {
        (Some(x),Some(y)) if ctx.len()==0=>proves_atom(x,y),"""
    receiver = change(receiver, anchor, """    if ctx.len()==0 && named_profile(sig,t,ty) {
        named_derivation(sig,t,ty)
    } else {
""" + anchor)
    receiver = change(receiver, "_=>other_derives(sig,arity,ctx,t,ty),\n    }\n}",
                      "_=>other_derives(sig,arity,ctx,t,ty),\n    } }\n}")
    receiver += "\nverus! {\n" + (HERE / "named.rs.in").read_text(encoding="utf8") + "\n}\n" + named
    if "mod grant_walk {" in receiver:
        receiver = attach_authorization(receiver)
    return definition_bodies.attach(receiver)


def attach_authorization(receiver):
    anchor = "pub(super) closed spec fn dependencies(j:Judgment)->Set<u32>"
    receiver = change(receiver, anchor, """pub(super) proof fn direct_opaque_name(j:Judgment,i:u32)
    requires super::name_of(j.term)==Some(i),(i as int)<j.signature.len(),
        j.signature[i as int].kind is Ordinary,j.signature[i as int].body.is_none(),
    ensures dependencies(j).contains(i)
{
    let p=seq![Syntax::Term(j.term),Syntax::Decl(i)];
    assert(p.drop_last() =~= seq![Syntax::Term(j.term)]);
    assert(syntax_path(j,p.drop_last()));assert(syntax_path(j,p));
    assert(named(j,i));
    let ids=Seq::new(j.signature.len(),|k:int|k as u32);
    assert(ids[i as int]==i);assert(ids.contains(i));
}
""" + anchor)
    return receiver + "\nverus! {\n" + (HERE / "named_grants.rs.in").read_text(encoding="utf8") + "\n}\n"


def check(verus, compiler, receiver, out):
    program = attach(receiver, compiler)
    verify_case(verus, out, "named_receiver", program)
    check_controls(verus, compiler, program, out)


def check_controls(verus, compiler, program, out):
    definition_bodies.check_controls(verus, compiler, program, out / "definition-bodies")
    for label, old, new, diagnostic, module, function in (
        ("infer_witness_as_its_type", "literal_instantiation(storage,d.ty,annotation)?",
         "literal_instantiation(storage,h.identity,annotation)?", "atom_of(tree_at(&a.terms,h))==Some(t)", "named_driver", "infer_leaf"),
        ("bypass_named_driver", "if bindings.is_empty() && selected(arena,&c.signature)",
         "if false && bindings.is_empty() && selected(arena,&c.signature)", "assert(bindings.len()>0 || !named_profile", None, "selected_context"),
        ("use_unrelated_grant", "                assert(grants.contains(i));",
         "                assert(grants.contains(i.wrapping_add(1)));",
         "assert(grants.contains(i.wrapping_add(1)))", None, "requested_named_witness"),
    ):
        if label == "use_unrelated_grant" and "mod grant_walk {" not in program:
            continue
        verify_case(verus, out, label, change(program, old, new), diagnostic, module=module, function=function)
    observed = run_example(compiler, out, "named_atomic_witness")
    (out / "compiled.log").write_text(observed, encoding="utf8")
    if "Named atomic witnesses: seven receiver decisions matched." not in observed.splitlines():
        raise ValueError(observed)
