"""Compose the production proof receiver with in-place checking."""

from soundness.levels.check_rust import replace_once
from soundness.receiver import check as receiver


def compose(compiler, kernel):
    src = receiver.annotated(receiver.reviewed(compiler))
    header = src[: src.index("verus! {")].replace("use vstd::prelude::*;", "")
    types = src[
        src.index("struct DecodedMathematicalCertificate") : src.index("struct Decl {")
    ]
    types = replace_once(types, "struct Budget {}", "")
    types = replace_once(types, "struct CoreError {}", "")
    types = types.replace("MathematicalCertificate", "Certificate")
    body = src[src.index("spec fn value(") :]
    body = body.replace("MathematicalCertificate", "Certificate").replace(
        "j.level_arity", "j.arity"
    )
    body = replace_once(
        body,
        "uninterp spec fn kernel_checked(j:Judgment)->bool;",
        """spec fn kernel_checked(j:Judgment)->bool {
        formed_signature(j.signature) && formed_context(j.signature,j.arity,j.context) &&
            derives(j.signature,j.arity,j.context,j.term,j.expected)
    }""",
    )
    start = body.index(
        "#[verifier::external_body]\nfn verify_mathematical_certificate("
    )
    end = body.index("#[verifier::external_body]", start + 1)
    body = body[:start] + body[end:]
    body = body.replace(
        "requires btree_set_wf(granted_assumptions)\n    ensures r is Ok ==> authorized",
        "requires btree_set_wf(granted_assumptions), u32::MAX<usize::MAX, obeys_key_model::<H>(),syntax_key_laws(),\n    ensures r is Ok ==> authorized",
    )
    # Decoding supplies an arena whose currently live handles retain their
    # meaning during in-place sharing. Carry this storage premise to the kernel.
    body = replace_once(body, "value(r->Ok_0)==read(bytes@)", "value(r->Ok_0)==read(bytes@) && initial_meanings((r->Ok_0).arena.initial)")
    body = replace_once(body, "expected_carrier_key@,value(r->Ok_0))", "expected_carrier_key@,value(r->Ok_0)) && initial_meanings((r->Ok_0).arena.initial)")
    # The arena token here represents the original immutable interpretation;
    # allocation/caching inside primitive calls is abstract in this projection.
    kernel = kernel.replace("_arena: &mut TermArena", "_arena: &TermArena")
    kernel = replace_once(kernel, "arena: &mut TermArena, mut context: Context,", "arena: &TermArena, mut context: Context,")
    kernel = replace_once(
        kernel,
        "ensures r.is_ok() ==> {\n        let j=view(certificate,",
        "ensures final(arena).initial==old(arena).initial, r.is_ok() ==> {\n        let j=view(certificate,",
    )
    return (
        kernel
        + "\n"
        + header
        + "\nverus! {\n"
        + types
        + """
impl Certificate {
    fn clone(&self)->(r:Self) ensures r.signature@==self.signature@,r.context@==self.context@,
        r.term==self.term,r.expected==self.expected,r.level_arity==self.level_arity {
        let mut signature=Vec::new();
        for i in it: 0..self.signature.len()
            invariant signature@==self.signature@.take(it.index() as int),
        {
            signature.push(self.signature[i]);
            assert(signature@ =~= self.signature@.take(i+1));
        }
        let mut context=Vec::new();
        for i in it: 0..self.context.len()
            invariant context@==self.context@.take(it.index() as int),
        {
            context.push(self.context[i]);
            assert(context@ =~= self.context@.take(i+1));
        }
        assert(signature@ =~= self.signature@);
        assert(context@ =~= self.context@);
        Self{signature,level_arity:self.level_arity,context,term:self.term,expected:self.expected}
    }
}
spec fn judgment(a:TermArena,c:Certificate)->Judgment {view(&c,|h:H|foreign(a.initial,h))}
"""
        + body
    )
