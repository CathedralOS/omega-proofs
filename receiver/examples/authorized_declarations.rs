use mathematical_kernel::{
    Budget, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

#[derive(Clone, Copy)]
enum Signature {
    Chain,
    ForwardReference,
    InvalidBody,
}

fn reference(arena: &mut TermArena, declaration: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: vec![],
    })
}

fn certificate(
    arena: &mut TermArena,
    signature: Signature,
    witness: Option<u32>,
    expected_level: u32,
) -> MathematicalCertificate {
    let small = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let large = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let rows = match signature {
        Signature::Chain => vec![
            Declaration::assumption(0, large),
            Declaration::assumption(0, large),
            Declaration::definition(0, large, reference(arena, 0)),
            Declaration::definition(0, large, reference(arena, 2)),
            Declaration::definition(0, large, small),
        ],
        Signature::ForwardReference => vec![
            Declaration::definition(0, large, reference(arena, 1)),
            Declaration::assumption(0, large),
        ],
        Signature::InvalidBody => vec![Declaration::definition(0, small, small)],
    };
    let witness = witness.map_or(small, |i| reference(arena, i));
    let expected = arena.insert(Term::Sort(Sort::Type(Level::Constant(expected_level))));
    MathematicalCertificate::with_signature(rows, vec![], witness, expected)
}

fn rejection(
    signature: Signature,
    witness: Option<u32>,
    attached: u32,
    requested: u32,
    grants: &[u32],
) -> Option<Error> {
    let mut sender = TermArena::new();
    let sent = certificate(&mut sender, signature, witness, attached);
    let actual = ProofTerm::Mathematical {
        type_identity: "ordinary".into(),
        certificate: encode_mathematical_certificate(&sender, &sent).unwrap(),
    };
    let mut caller = TermArena::new();
    caller.insert(Term::Two);
    let request = certificate(&mut caller, signature, None, requested);
    let key = mathematical_carrier_key(&caller, &request).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "ordinary",
        &key,
        &grants.iter().copied().collect(),
        &mut Budget::default(),
    )
    .err()
}

fn main() {
    use Signature::{Chain, ForwardReference, InvalidBody};

    assert!(rejection(Chain, Some(3), 1, 1, &[0]).is_none());
    assert!(matches!(
        rejection(Chain, Some(3), 1, 1, &[1, 2, 3]),
        Some(Error::UngrantedAssumptions(missing)) if missing == BTreeSet::from([0])
    ));
    assert!(rejection(Chain, Some(4), 1, 1, &[]).is_none());
    assert!(matches!(
        rejection(Chain, Some(3), 0, 0, &[0]),
        Some(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        rejection(ForwardReference, None, 1, 1, &[]),
        Some(Error::Kernel(CoreError::UnknownDeclaration {
            declaration: 1,
            signature_len: 0
        }))
    ));
    assert!(matches!(
        rejection(InvalidBody, None, 1, 1, &[]),
        Some(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        rejection(Chain, Some(3), 1, 0, &[0]),
        Some(Error::KernelCarrierMismatch)
    ));
    println!("Seven ordinary certificate decisions matched.");
}
