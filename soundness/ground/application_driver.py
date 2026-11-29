"""Install the source-derived dependent application path on the concrete receiver."""

from pathlib import Path

from soundness.application.check import change
from soundness.ground import variable_bounds
from soundness.ground.application_frames import arms, audit_pi_head
from soundness.ground.declarations import KERNEL
from soundness.ground.driver import change_in_module, matching
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).parent


def text(name):
    return (HERE / name).read_text(encoding="utf8")


def signature(code):
    code = variable_bounds.attach(code)
    # A function declaration needs all decoded type handles live; the same
    # transfer proof already used after checking establishes that precondition.
    code = change(
        code,
        "    let signature = check_signature(arena, &certificate.signature, budget)?;",
        """    proof {transfer_fields(&start,&input,&shared,&certificate);
        assert forall|k:int|0<=k<certificate.signature.len() implies known(&shared,physical((#[trigger] certificate.signature@[k]).ty)) by {
           assert(syntax_set(&shared).contains(certificate.signature@[k].ty));
        }}
    let signature = check_signature(arena, &certificate.signature, budget)?;""",
    )
    code = change(
        code,
        "    if !selected(arena,sig) {return check_other_signature(arena,sig,budget);}",
        """    if select_functions(arena,sig) {return check_functions(arena,sig);}
    if !selected(arena,sig) {return check_other_signature(arena,sig,budget);}""",
    )
    code = change(
        code,
        "    requires !ordinary_value_signature(signatures(&old(arena).terms,sig@)),allocation_ready",
        "    requires !function_signature(signatures(&old(arena).terms,sig@)),!ordinary_value_signature(signatures(&old(arena).terms,sig@)),allocation_ready",
    )
    code = change(
        code,
        "else {other_formed_signature(sig)}",
        "else if function_signature(sig) {formed_functions(sig,sig.len() as int)} else {other_formed_signature(sig)}",
    )
    i = code.index("fn verify_mathematical_certificate(")
    j = code.index("requires ", i) + len("requires ")
    code = code[:j] + "variable_bounds(old(arena)), " + code[j:]
    i = code.index("fn check_signature(")
    j = code.index("requires ", i) + len("requires ")
    code = (
        code[:j]
        + "variable_bounds(old(arena)),known_types(&old(arena).terms,sig@), "
        + code[j:]
    )
    code = variable_bounds.post(
        code,
        "fn check_signature(",
        "function_signature(signatures(&old(arena).terms,sig@)) ==> variable_bounds(final(arena))",
    )
    i = code.index("mod product_driver {")
    a, b = code[:i], code[i:]
    b = change(
        b,
        "term:super::H, product:super::ProductInput }",
        "term:super::H, product:super::ProductInput, checked_bounds:bool }",
    )
    b = change(
        b,
        "super::supplied(&o.arena,o.term,o.product)",
        "super::supplied(&o.arena,o.term,o.product) && (o.checked_bounds ==> super::variable_bounds(s))",
    )
    b = change(
        b,
        "Origin{arena:storage.terms,term,product:p}",
        "Origin{arena:storage.terms,term,product:p,checked_bounds:super::variable_bounds(storage)}",
    )
    b = change(
        b,
        "pub(super) fn check(storage:",
        text("application_formation.rs.in") + "\npub(super) fn check(storage:",
    )
    return a + b + "\nverus! {\n" + text("application_signature.rs.in") + "\n}\n"


def attach(code, compiler):
    audit_pi_head((compiler / KERNEL / "conversion.rs").read_text(encoding="utf8"))
    code = signature(code)
    p = code.index("mod product_driver {")
    end = matching(code, code.index("{", p))
    app = code[p:end].replace("mod product_driver", "mod application_driver")
    i = app.index("        Row::Complex(Extra::Product(p))=>match lower(a)")
    j = app.index("\n    }\n}", i)
    app = (
        app[:i]
        + """        Row::Complex(Extra::Apply(k))=>k.arity==0 && match lower(a) {
            Some(t)=>super::application_result(k.pi.shape,k.call.syntax.argument,t),None=>false},
        Row::Complex(Extra::Function(k))=>k.arity==0 && a==Row::Complex(Extra::Pi(k)),
        Row::Complex(Extra::Pi(_))=>false,"""
        + app[j:]
    )
    i = app.index("#[derive", app.index("spec fn backed("))
    j = app.index("// The keys are scope", i)
    app = app[:i] + text("applied_storage.rs.in") + app[j:]
    i = app.index("// The literal stored type")
    j = app.index("fn focus(", i)
    inference = text("applied_infer.rs.in")
    for tag, body in arms(
        (compiler / KERNEL / "typing.rs").read_text(encoding="utf8"),
        (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8"),
    ).items():
        inference = change(inference, "@@" + tag + "@@", body)
    app = app[:i] + inference + app[j:]
    app = change(
        app,
        "fn focus(node:Row)->(r:Option<(Handle,usize)>) ensures r.is_none(),",
        "fn focus(node:Row)->(r:Option<(Handle,usize)>) requires !(node is Complex) || (node matches Row::Complex(Extra::Pi(_))), ensures r.is_none(),",
    )
    app = change(
        app,
        "fn normal(term:Handle)->(r:Result<Handle,()>) requires !(term.row is Complex),",
        "fn normal(term:Handle)->(r:Result<Handle,()>) requires !(term.row is Complex) || (term.row matches Row::Complex(Extra::Pi(_))),",
    )
    i = app.index("pub(super) fn formation_sort(")
    app = app[:i] + text("applied_check.rs.in") + "\n}\n}\n"
    i = app.index("    FormationDomain{formation:Formation")
    j = app.index("    RememberInference{", i)
    app = (
        app[:i]
        + """    ApplyFunction{function:Handle,argument:Handle},ApplyArgument{domain:Handle,codomain:super::H,argument:Handle},
    ApplyDomain{domain:Handle,codomain:super::H,argument:Handle,argument_type:Handle},
    ComparedArgument{domain:Handle,codomain:super::H,argument:Handle,argument_type:Handle},
"""
        + app[j:]
    )
    app = change(
        app,
        "expected_input:Handle,cache:&mut Cache)",
        "expected_input:Handle,cache:&mut Cache,sig:&[super::Declaration])",
    )
    app = change(
        app,
        "requires !(expected_input.row is Complex),",
        "requires term_input.row==Row::Complex(Extra::Apply(origin@.input)),sig@==origin@.signature,!(expected_input.row is Complex),",
    )
    app = app.replace(
        "invariant stable(storage,origin@),cache.valid",
        "invariant sig@==origin@.signature,term_input.row==Row::Complex(Extra::Apply(origin@.input)),stable(storage,origin@),cache.valid",
    )
    app = change(
        app,
        "infer_leaf(storage,origin,node,cache,&mut pending,&mut context)",
        "infer_leaf(storage,origin,node,cache,&mut pending,&mut context,sig)",
    )
    code = change(
        code,
        "    if ctx.len()==0 && product_shape(t).is_some() && atom_of(ty).is_some() {",
        """    if ctx.len()==0 && function_signature(sig) && call_shape(t).is_some() && atom_of(ty).is_some() {
        application_rule(sig,call_shape(t).unwrap(),atom_of(ty).unwrap())
    } else if ctx.len()==0 && product_shape(t).is_some() && atom_of(ty).is_some() {""",
    )
    i = code.index("fn selected_context(")
    j = code.index("requires ", i) + len("requires ")
    code = (
        code[:j]
        + "(function_signature(context.sig@) ==> variable_bounds(old(arena))),known_types(&old(arena).terms,c.signature@),"
        + code[j:]
    )
    code = change(
        code,
        "    if bindings.is_empty() {\n        if let (Some(p),Some(a))=(observe_product",
        """    if bindings.is_empty() && select_functions(arena,&c.signature) {
        if let (Some(call),Some(t))=(observe_call(arena,term),observe(arena,expected)) {
            check_application(arena,&c.signature,call,expected,t)?;
            return Ok(());
        }
    }
    assert(bindings.len()>0 || !function_signature(context.sig@) || call_shape(tree_at(&arena.terms,term)).is_none() ||
           atom_of(tree_at(&arena.terms,expected)).is_none());
    if bindings.is_empty() {
        if let (Some(p),Some(a))=(observe_product""",
    )
    code = change(
        code,
        "    let ghost typed=arena.terms;",
        """    proof {
        assert forall|k:int|0<=k<certificate.signature.len() implies known(&arena.terms,physical((#[trigger] certificate.signature@[k]).ty)) by {
            let row=certificate.signature@[k];old_witness(&shared,&arena.terms,physical(row.ty));
        }
    }
    let ghost typed=arena.terms;""",
    )
    code = change(
        code,
        "pub(super) proof fn direct_opaque_name(",
        text("application_grants.rs.in") + "\npub(super) proof fn direct_opaque_name(",
    )
    code += "\nverus! {\n" + text("application_request.rs.in") + "\n}\n"
    return code + "\nverus! {\n" + text("application_rules.rs.in") + "\n}\n" + app


def check_controls(verus, compiler, code, out):
    conversion = (compiler / KERNEL / "conversion.rs").read_text(encoding="utf8")
    changed = change(
        conversion,
        "fn weak_head_focus(node: &Term) -> Option<(TermHandle, usize)> {\n    match node {",
        "fn weak_head_focus(node: &Term) -> Option<(TermHandle, usize)> {\n    match node {\n        Term::Pi { domain, .. } => Some((*domain, 0)),",
    )
    try:
        audit_pi_head(changed)
    except ValueError as error:
        if "Review reachable Pi normalization pattern" not in str(error):
            raise
    else:
        raise AssertionError("The projection erased a reachable Pi head step")
    for name, before, after, diagnostic, function, module in (
        (
            "bypass_application_driver",
            "if bindings.is_empty() && select_functions(arena,&c.signature) {",
            "if false && bindings.is_empty() && select_functions(arena,&c.signature) {",
            "assert(bindings.len()>0 || !function_signature(context.sig@)",
            "selected_context",
            None,
        ),
        (
            "compare_domain_to_itself",
            "Query::ordinary(argument_type, domain, shared_type)",
            "Query::ordinary(domain, domain, shared_type)",
            "assert(super::proves_atom(a.call.syntax.argument,a.pi.shape.domain))",
            "infer_leaf",
            "application_driver",
        ),
        (
            "return_codomain_instead_of_argument",
            "super::Fiber::Variable(_)=>Handle{identity:pair,row:x.row}",
            "super::Fiber::Variable(_)=>Handle{identity:codomain,row:x.row}",
            "postcondition not satisfied",
            "substitute_fiber",
            "application_driver",
        ),
        (
            "mark_bound_variable_closed",
            "if let Term::Variable(index)=row {return index.checked_add(1);}",
            "if let Term::Variable(index)=row {return Some(*index);}",
            "right_bound(row,r)",
            "TermArena::row_bound",
            None,
        ),
        (
            "grant_another_function",
            "assert(grants@.contains(c.index));",
            "assert(grants@.contains(c.index.wrapping_add(1)));",
            "assert(grants@.contains(c.index.wrapping_add(1)))",
            "verify_application_request",
            None,
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            change_in_module(code, module, before, after),
            diagnostic,
            function=function,
            module=module,
        )
    observed = run_example(compiler, out, "applied_result")
    if (
        "Dependent application: 14 public receiver decisions matched."
        not in observed.splitlines()
    ):
        raise ValueError(observed)
    (out / "compiled.log").write_text(observed, encoding="utf8")
