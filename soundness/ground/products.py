"""Compose dependent product or pair inference with the closed certificate checker."""

from pathlib import Path

from soundness.application.check import change
from soundness.ground.declarations import KERNEL
from soundness.ground.driver import matching
from soundness.ground.product_frames import audit_children, frames
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).parent


def template(name):
    return (HERE / name).read_text(encoding="utf8")


def driver(code, compiler):
    named = code.index("mod named_driver {")
    start = code.index("{", named)
    proc = code[named : matching(code, start)]
    proc = change(proc, "mod named_driver", "mod product_driver")
    proc = change(proc, "Named(super::H,u32,super::H,super::Atom)", "Complex(Extra)")
    proc = change(
        proc,
        "Row::Named(_,_,_,ty)=>a==lift(ty),",
        """Row::Complex(Extra::Product(p))=>match lower(a) {
            Some(t)=>super::product_rule(p.shape,t),None=>false
        },
        Row::Complex(Extra::Variable(i,d))=>i==0 && a==lift(d),""",
    )
    proc = change(
        proc, " && (match h.row {Row::Named(id,_,_,_)=>id==h.identity,_=>true})", ""
    )
    proc = (
        proc[: proc.index("type Storage=")]
        + template("product_storage.rs.in")
        + proc[proc.index("// The keys are scope") :]
    )
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    audit_children(
        typing, (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    )
    infer = change(
        template("product_infer.rs.in"),
        "@@FRAMES@@",
        frames(typing, term),
    )
    proc = (
        proc[: proc.index("fn infer_leaf(")] + infer + proc[proc.index("fn focus(") :]
    )
    proc = (
        proc[: proc.index("pub(super) fn check(storage:")]
        + template("product_check.rs.in")
        + "\n}\n}\n"
    )
    proc = change(
        proc,
        "struct Cache {",
        "struct Cache {\n    scopes:std::collections::HashMap<u128,usize>,active_bindings:Vec<(super::H,usize)>,",
    )
    proc = change(
        proc,
        "&&& vstd::std_specs::hash::hash_map_inv(&self.types)",
        "&&& vstd::std_specs::hash::hash_map_inv(&self.scopes)\n        &&& vstd::std_specs::hash::hash_map_inv(&self.types)",
    )
    proc = change(
        proc,
        "Cache{types:std::collections::HashMap::new(),",
        "Cache{scopes:std::collections::HashMap::new(),active_bindings:Vec::new(),types:std::collections::HashMap::new(),",
    )
    proc = change(
        proc,
        "fn infer_atom(node:",
        template("product_scope.rs.in") + "\nfn infer_atom(node:",
    )
    proc = change(
        proc,
        "let scope=0usize;",
        "let scope=if storage.required_bindings(super::unpack(term.identity))==Some(0) {0usize} else {cache.scope(&[])};",
    )
    proc = proc.replace(" is Named", " is Complex").replace(
        "Row::Named(..)", "Row::Complex(..)"
    )
    proc = change(
        proc,
        "requires backed(rows@,left),backed(rows@,right),",
        "requires backed(rows@,left),backed(rows@,right),!(left.row is Complex),!(right.row is Complex),",
    )
    proc = change(
        proc, "cache:&mut Cache,sig:&[super::Declaration]", "cache:&mut Cache"
    )
    proc = proc.replace("sig@==origin@.signature,", "")
    proc = change(
        proc,
        "let result=infer_leaf(storage,origin,node,sig);\n        proof {retain(before,world(storage,origin@),pending@,cache);}",
        """let ghost prior=*cache;
        let result=infer_leaf(storage,origin,node,cache,&mut pending,&mut context);
        proof {if result.is_ok() {retain(before,world(storage,origin@),pending@,&prior);}}""",
    )
    proc = change(proc, "Vec::<u8>::new()", "Vec::<super::H>::new()")
    proc = change(
        proc,
        "enum Pending {",
        """enum Pending {
    FormationDomain{formation:Formation,domain:Handle,codomain:Handle},
    FormationCodomain{formation:Formation,codomain:Handle,domain_sort:Sort,prefix:usize},""",
    )
    return proc


def attach(code, compiler):
    module = driver(code, compiler)
    code = change(
        code,
        "    if ctx.len()==0 && named_profile(sig,t,ty) {",
        """    if ctx.len()==0 && product_shape(t).is_some() && atom_of(ty).is_some() {
        product_rule(product_shape(t).unwrap(),atom_of(ty).unwrap())
    } else if ctx.len()==0 && named_profile(sig,t,ty) {""",
    )
    code = change(
        code,
        "    if bindings.is_empty() && selected(arena,&c.signature) {",
        """    if bindings.is_empty() {
        if let (Some(p),Some(a))=(observe_product(arena,term),observe(arena,expected)) {
            product_driver::check(arena,term,p,expected,a)?;
            return Ok(());
        }
    }
    assert(bindings.len()>0 || product_shape(tree_at(&arena.terms,term)).is_none() || atom_of(tree_at(&arena.terms,expected)).is_none());
    if bindings.is_empty() && selected(arena,&c.signature) {""",
    )
    return code + "\nverus! {\n" + template("product_rules.rs.in") + "\n}\n" + module


def check_controls(verus, compiler, code, out):
    for label, before, after, diagnostic, function, module in (
        (
            "bind_body_to_itself",
            "bindings.push(domain.identity);",
            "bindings.push(codomain.identity);",
            "assert(bindings@ =~= seq![p.domain])",
            "infer_leaf",
            "product_driver",
        ),
        (
            "remember_type_as_subject",
            "cache.insert((saved,term),ty);",
            "cache.insert((saved,ty),ty);",
            "final(cache).valid(world(final(s),o@))",
            "child",
            "product_driver",
        ),
        (
            "lose_larger_universe",
            "domain_sort.level().max(codomain_sort.level())",
            "domain_sort.level().min(codomain_sort.level())",
            "proves_row(h.row,v.row)",
            "infer_leaf",
            "product_driver",
        ),
        (
            "bypass_product_driver",
            "if let (Some(p),Some(a))=(observe_product(arena,term),observe(arena,expected)) {",
            "if let (Some(p),Some(a))=(None::<ProductInput>,observe(arena,expected)) {",
            "product_shape(tree_at(&arena.terms,term)).is_none()",
            "selected_context",
            None,
        ),
    ):
        if module == "product_driver":
            start = code.index("mod product_driver {")
            stop = matching(code, code.index("{", start))
            mutant = code[:start] + change(code[start:stop], before, after) + code[stop:]
        else:
            mutant = change(code, before, after)
        verify_case(
            verus,
            out,
            label,
            mutant,
            diagnostic,
            function=function,
            module=module,
        )
    observed = run_example(compiler, out, "product_formation")
    if (
        "Dependent formation: 18 public receiver decisions matched."
        not in observed.splitlines()
    ):
        raise ValueError(observed)
    (out / "compiled.log").write_text(observed, encoding="utf8")
