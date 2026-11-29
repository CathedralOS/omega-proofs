use super::{Contract, Result};
use mathematical_kernel::{
    Budget, Declaration, MathematicalCertificate, Term, TermArena, certificate_assumption_closure,
};
use proof_admission::verify_bounded_theorem;
use terminal_codec::{DecodedMathematicalCertificate, encode_mathematical_certificate};
use terminal_psi::{ProofNode, ProofRule};

// Reconstruct the integer theory for precisely this statement. Checking the
// declaration bytes prevents a different assumption at the same index from
// passing a comparison of closure indices alone.
pub(crate) fn verify_order_signature(
    proof: &mut DecodedMathematicalCertificate,
    contract: &Contract,
) -> Result<()> {
    let [first, second] = contract.premises.as_slice() else {
        return Err("integer transitivity needs two bounds".into());
    };
    let premise = |index, conclusion| {
        Box::new(ProofNode {
            rule: ProofRule::Assumption { index },
            conclusion,
        })
    };
    let transitivity = ProofNode {
        rule: ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: premise(0, first.clone()),
            middle_less_or_equal_right: premise(1, second.clone()),
        },
        conclusion: contract.goal.clone(),
    };
    let mut reference = verify_bounded_theorem(
        &contract.subjects,
        &[],
        &[],
        &contract.goal,
        &contract.premises,
        &[],
        &transitivity,
        &mut Budget::default(),
    )
    .map_err(|e| format!("cannot reconstruct the integer-order theory: {e:?}"))?
    .denotation;
    if signature_bytes(&mut proof.arena, &proof.certificate.signature)?
        != signature_bytes(&mut reference.arena, &reference.certificate.signature)?
    {
        return Err(
            "the saved integer theory differs from the receiver's transitivity theory".into(),
        );
    }
    let expected = certificate_assumption_closure(&reference.arena, &reference.certificate);
    let actual = certificate_assumption_closure(&proof.arena, &proof.certificate);
    if actual != expected || expected.len() != 5 {
        return Err(format!(
            "integer assumption closure mismatch: expected {expected:?}, received {actual:?}"
        )
        .into());
    }
    Ok(())
}

// Encode the entire ordered signature with the same closed, dependency-free
// witness on both sides. The encoder includes every declaration and body.
pub(crate) fn signature_bytes(arena: &mut TermArena, signature: &[Declaration]) -> Result<Vec<u8>> {
    let term = arena.insert(Term::TwoZero);
    let ty = arena.insert(Term::Two);
    Ok(encode_mathematical_certificate(
        arena,
        &MathematicalCertificate::with_signature(signature.to_vec(), vec![], term, ty),
    )?)
}
