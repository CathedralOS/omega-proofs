use mathematical_kernel::{
    Budget, CoreError, Declaration, MathematicalCertificate, Term, TermArena,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

fn refusal(depth: u32, forward: bool, grants: &[u32]) -> Option<Error> {
    let mut arena = TermArena::new();
    let empty = arena.insert(Term::Empty);
    // Both assumptions have the same type. Only ordinal one starts the chain.
    let mut rows = vec![
        Declaration::assumption(0, empty),
        Declaration::assumption(0, empty),
    ];
    for n in 0..depth {
        let previous = if forward && n == 0 { 3 } else { 1 + n };
        let body = arena.insert(Term::Constant {
            declaration: previous,
            levels: vec![],
        });
        rows.push(Declaration::definition(0, empty, body));
    }
    let witness = arena.insert(Term::Constant {
        declaration: depth + 1,
        levels: vec![],
    });
    let receipt = MathematicalCertificate::with_signature(rows, vec![], witness, empty);
    let actual = ProofTerm::Mathematical {
        type_identity: "chain".into(),
        certificate: encode_mathematical_certificate(&arena, &receipt).unwrap(),
    };
    let key = mathematical_carrier_key(&arena, &receipt).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "chain",
        &key,
        &grants.iter().copied().collect(),
        &mut Budget::default(),
    )
    .err()
}

fn main() {
    assert!(refusal(0, false, &[1]).is_none());
    assert!(refusal(12, false, &[1]).is_none());
    assert!(
        matches!(refusal(12,false,&[0,13]),Some(Error::UngrantedAssumptions(missing)) if missing==BTreeSet::from([1]))
    );
    assert!(matches!(
        refusal(12, true, &[0, 1, 3]),
        Some(Error::Kernel(CoreError::UnknownDeclaration {
            declaration: 3,
            signature_len: 2
        }))
    ));
    println!(
        "Named definition bodies: direct and 12-step Empty witnesses, exact missing grant and forward refusal matched."
    );
}
