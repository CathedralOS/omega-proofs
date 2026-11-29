"""Compose the pinned batch loop with the same import and declaration proofs as the receiver."""

from soundness.batch.check import generate, reviewed
from soundness.key_binding.check import prepare as bound_receiver
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case


def program(compiler, sources):
    base = bound_receiver(compiler)
    # The full declaration includes its two handle components, kind, arity and body.
    dispatch = "self.certificate_from(ImportSource::AnotherArena(source), certificate)"
    if sources["certificate.rs"].count(dispatch) != 1:
        raise ValueError("Review batch import's source arena selection")
    frame = generate(sources)
    equality = frame[
        frame.index("impl PartialEqSpecImpl for Declaration") : frame.index(
            "struct Certificate {"
        )
    ]
    base = base.replace(
        "#[derive(Copy,Clone)]\npub ",
        "#[derive(Copy,Clone,PartialEq,Eq,Structural)]\npub ",
    )
    base = replace_once(
        base,
        "struct Signature { declarations:",
        "#[derive(Copy,Clone)]\nstruct Signature { declarations:",
    )
    suffix = frame[frame.index("type Cache = ") :]
    suffix = suffix.replace(
        "(#[trigger] rows[i]).0@ == rows[i].1.key@",
        "signature_meanings((#[trigger] rows[i]).0@) == rows[i].1.declarations@",
    )
    suffix = suffix.replace("signature_formed(", "batch_formed(")
    suffix = suffix.replace(
        "(r->Ok_0).key@==certificate.signature@",
        "(r->Ok_0).declarations@==signature_meanings(certificate.signature@)",
    )
    suffix = suffix.replace(
        "(#[trigger] signatures@[j]).0@==signatures@[j].1.key@",
        "signature_meanings((#[trigger] signatures@[j]).0@)==signatures@[j].1.declarations@",
    )
    suffix = suffix.replace(
        "get_signature<K:Kernel>(k:&mut K,",
        "get_signature(arena:&TermArena,budget:&mut Budget,",
    )
    suffix = replace_once(
        suffix,
        "k.check_signature(&certificate.signature)",
        "checked_signature(arena,&certificate.signature,budget)",
    )
    suffix = suffix.replace(
        "check_item<K:Kernel>(k:&mut K,",
        "check_item(arena:&TermArena,budget:&mut Budget,by_syntax:&mut Intern,",
    )
    inv = "hash_map_inv(&by_syntax) && interns(by_syntax.deep_view())"
    pre = "obeys_key_model::<H>(),syntax_key_laws(),hash_map_inv(&*old(by_syntax)),interns(old(by_syntax).deep_view())"
    suffix = replace_once(
        suffix,
        "requires cache_ok(old(signatures)@)\n    ensures cache_ok(final(signatures)@), r is Ok ==> checked(moved(source,input))",
        f"requires {pre},cache_ok(old(signatures)@)\n    ensures cache_ok(final(signatures)@),r is Ok ==> hash_map_inv(&*final(by_syntax)) && interns(final(by_syntax).deep_view()) && kernel_checked(original(source,input))",
    )
    suffix = replace_once(
        suffix,
        "k.import(source,input)",
        "certificate_from(Source::AnotherArena(source),input,by_syntax)",
    )
    suffix = replace_once(
        suffix, "get_signature(k,signatures,", "get_signature(arena,budget,signatures,"
    )
    a = suffix.index("            context.signature.key@")
    b = suffix.index("        decreases certificate.context.len()-pos", a)
    suffix = (
        suffix[:a]
        + """            context.sig@==signature_meanings(certificate.signature@),
            context.level_arity==certificate.level_arity,formed_signature(context.sig@),
            formed_context(context.sig@,context.level_arity,context.bindings@),
            context.bindings@==meanings(certificate.context@.take(pos as int)),
"""
        + suffix[b:]
    )
    suffix = replace_once(
        suffix,
        "match k.infer_sort(&context,binding)",
        "match infer_sort(arena,&context,binding,budget)",
    )
    suffix = replace_once(
        suffix,
        "        context=context.extend(",
        """        proof {
            extend_formed(context.sig@,context.level_arity,context.bindings@,meaning(binding));
            assert(context.bindings@.push(meaning(binding)) =~= meanings(certificate.context@.take(pos+1)));
        }
        context=context.extend(""",
    )
    suffix = replace_once(
        suffix,
        "assert(context.bindings@ =~= certificate.context@);",
        """assert(context.bindings@ =~= meanings(certificate.context@));
    assert(view(&certificate,|h:H|dest(h))==original(source,input));""",
    )
    suffix = replace_once(
        suffix,
        "match k.check_type(&context,certificate.term,certificate.expected)",
        "match check_type(arena,&context,certificate.term,certificate.expected,budget)",
    )
    suffix = suffix.replace(
        "checked(moved(inputs[j].0,&inputs[j].1))",
        "kernel_checked(original(inputs[j].0,&inputs[j].1))",
    )
    suffix = replace_once(
        suffix,
        "fn batch<K:Kernel>(k:&mut K,",
        "fn batch(arena:&TermArena,budget:&mut Budget,",
    )
    suffix = replace_once(
        suffix,
        "    ensures match r {",
        "    requires obeys_key_model::<H>(),syntax_key_laws(),\n    ensures match r {",
    )
    suffix = replace_once(
        suffix,
        "    let mut signatures: Cache=",
        """    broadcast use group_hash_axioms;
    let mut by_syntax=Intern::new();
    proof {reveal(vstd::std_specs::hash::hash_map_deep_view_impl); assert(by_syntax.deep_view() =~= Map::empty());}
    let mut signatures: Cache=""",
    )
    suffix = replace_once(
        suffix,
        "invariant ordinal<=certificates.len(),",
        f"invariant {inv},ordinal<=certificates.len(),",
    )
    suffix = replace_once(
        suffix,
        "check_item(k,&mut signatures,",
        "check_item(arena,budget,&mut by_syntax,&mut signatures,",
    )
    suffix = suffix.replace(
        "fn check_item(arena:",
        "#[verifier::loop_isolation(false)]\nfn check_item(arena:",
    )
    suffix = suffix.replace(
        "fn batch(arena:", "#[verifier::loop_isolation(false)]\nfn batch(arena:"
    )
    suffix = replace_once(
        suffix,
        "    let mut pos=0usize;",
        """    assert((|h:H|origin(Source::AnotherArena(source),h)) =~= (|h:H|foreign(source,h)));
    assert(view(&certificate,|h:H|dest(h))==original(source,input));
    assert(meanings(certificate.context@.take(0)) =~= Seq::<int>::empty());
    let mut pos=0usize;""",
    )
    return (
        base
        + "\nuse vstd::std_specs::cmp::PartialEqSpecImpl;\nverus! {\n"
        + equality
        + """
spec fn batch_formed(ds:Seq<Declaration>)->bool {formed_signature(signature_meanings(ds))}
spec fn original(source:u64,c:&Certificate)->Judgment {view(c,|h:H|foreign(source,h))}
"""
        + suffix
    )


def check(verus, compiler, out):
    sources = reviewed()
    model = program(compiler, sources)
    verify_case(verus, out, "batch_import", model)

    for name, before, after, diagnostic in [
        (
            "read_another_arena",
            "certificate_from(Source::AnotherArena(source),input",
            "certificate_from(Source::AnotherArena(0),input",
            "assertion failed",
        ),
        (
            "reuse_same_length",
            "let yes=*declarations == certificate.signature;",
            "let yes=declarations.len() == certificate.signature.len();",
            "assertion failed",
        ),
        (
            "proof_as_expected",
            "check_type(arena,&context,certificate.term,certificate.expected,budget)",
            "check_type(arena,&context,certificate.term,certificate.term,budget)",
            "postcondition not satisfied",
        ),
        (
            "skip_remaining_judgments",
            "while ordinal<certificates.len()",
            "while false",
            "postcondition not satisfied",
        ),
    ]:
        verify_case(verus, out, name, replace_once(model, before, after), diagnostic)
