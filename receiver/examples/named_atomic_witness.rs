use mathematical_kernel::{
    Budget, CoreError, Declaration, MathematicalCertificate, Term, TermArena,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

fn certificate(a: &mut TermArena, ordinal: u32, empty_goal: bool) -> MathematicalCertificate {
    let empty = a.insert(Term::Empty);
    let two = a.insert(Term::Two);
    let zero = a.insert(Term::TwoZero);
    let signature = vec![
        Declaration::assumption(0, empty),
        Declaration::definition(0, two, zero),
        Declaration::assumption(2, two),
        Declaration::assumption(0, empty),
    ];
    let witness = a.insert(Term::Constant {
        declaration: ordinal,
        levels: vec![],
    });
    MathematicalCertificate::with_signature(
        signature,
        vec![],
        witness,
        if empty_goal { empty } else { two },
    )
}

fn check(i: u32, sent_empty: bool, wanted_empty: bool, grants: &[u32]) -> Result<(), Error> {
    let mut arena = TermArena::new();
    let sent = certificate(&mut arena, i, sent_empty);
    let actual = ProofTerm::Mathematical {
        type_identity: "ordinary".into(),
        certificate: encode_mathematical_certificate(&arena, &sent).unwrap(),
    };
    let mut caller = TermArena::new();
    caller.insert(Term::TwoOne);
    let request = certificate(&mut caller, i, wanted_empty);
    let key = mathematical_carrier_key(&caller, &request).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "ordinary",
        &key,
        &grants.iter().copied().collect(),
        &mut Budget::default(),
    )
}

fn main() {
    check(0, true, true, &[0]).unwrap();
    assert!(
        matches!(check(0, true, true, &[3]), Err(Error::UngrantedAssumptions(g)) if g == BTreeSet::from([0]))
    );
    check(1, false, false, &[]).unwrap();
    assert!(matches!(
        check(1, true, true, &[1]),
        Err(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        check(2, false, false, &[2]),
        Err(Error::Kernel(CoreError::DeclarationArityMismatch {
            declaration: 2,
            expected: 2,
            supplied: 0,
        }))
    ));
    assert!(matches!(
        check(4, false, false, &[]),
        Err(Error::Kernel(CoreError::UnknownDeclaration {
            declaration: 4,
            signature_len: 4,
        }))
    ));
    assert!(matches!(
        check(0, true, false, &[0]),
        Err(Error::KernelCarrierMismatch)
    ));
    println!("Named atomic witnesses: seven receiver decisions matched.");
}
