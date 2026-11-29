from pathlib import Path

from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
SOURCE = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/certificate.rs")


def annotated(compiler):
    rust = (compiler / SOURCE).read_text(encoding="utf-8")
    body = unique_match(rust, r"^pub fn verify_mathematical_certificate\(\s*arena: &mut TermArena,\s*certificate: &MathematicalCertificate,\s*budget: &mut Budget,\s*\) -> Result<\(\), CoreError> (\{.*?^\})")
    body = replace_once(body, "for &binding in &certificate.context {", """proof {
            assert(meanings(certificate.context@.take(0)) =~= Seq::<int>::empty());
        }
        for &binding in iter: &certificate.context
        invariant
            context.sig@ == meanings(certificate.signature@),
            context.level_arity == certificate.level_arity,
            formed_signature(context.sig@),
            formed_context(context.sig@, context.level_arity, context.bindings@),
            context.bindings@ == meanings(certificate.context@.take(iter.index())),
        {
            let ghost previous = context.bindings@;""")
    body = replace_once(body, "context = context.extend(binding);", """proof {
                extend_formed(context.sig@, context.level_arity, previous, meaning(binding));
                assert(previous.push(meaning(binding)) =~= meanings(certificate.context@.take(iter.index() + 1)));
            }
            context = context.extend(binding);""")
    body = replace_once(body, "    check_type(", """    proof {
        assert(certificate.context@.take(certificate.context@.len() as int) =~= certificate.context@);
        assert(context.bindings@ == meanings(certificate.context@));
    }
    check_type(""")
    return replace_once((HERE / "entry.rs.in").read_text(encoding="utf-8"), "@@BODY@@", body)


def check(verus, compiler, out):
    source = annotated(compiler)
    verify_case(verus, out, "single", source)
    no_formation = replace_once(source, "infer_sort(arena, &context, binding, budget)?;", "")
    verify_case(verus, out, "unchecked_context", no_formation, "precondition not satisfied")
    wrong_goal = replace_once(source, "certificate.expected,\n        budget,", "certificate.term,\n        budget,")
    verify_case(verus, out, "wrong_goal", wrong_goal, "postcondition not satisfied")
