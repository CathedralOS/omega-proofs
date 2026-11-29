use mathematical_kernel::{Budget, MathematicalCertificate, Term, TermArena};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, decode_mathematical_certificate,
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};

const ATOMS: [(u8, Term); 4] = [
    (10, Term::Two),
    (11, Term::TwoZero),
    (12, Term::TwoOne),
    (21, Term::Empty),
];

fn frame(witness: u8, expected: u8) -> Vec<u8> {
    let mut bytes = b"PSICORE\0\x05\0".to_vec();
    let distinct = witness != expected;
    bytes.extend(0u32.to_le_bytes());
    bytes.extend((1 + u32::from(distinct)).to_le_bytes());
    bytes.push(witness);
    if distinct {
        bytes.push(expected);
    }
    for field in [0, 0, 0, u32::from(distinct)] {
        bytes.extend(field.to_le_bytes());
    }
    bytes
}

fn main() {
    let mut arena = TermArena::new();
    for (w, witness) in ATOMS {
        for (t, expected) in ATOMS {
            let wh = arena.insert(witness.clone());
            let th = arena.insert(expected);
            assert_ne!(wh, th);
            let certificate = MathematicalCertificate::closed(vec![], wh, th);
            let bytes = frame(w, t);
            assert_eq!(
                encode_mathematical_certificate(&arena, &certificate).unwrap(),
                bytes
            );
            assert_eq!(
                mathematical_carrier_key(&arena, &certificate).unwrap(),
                frame(t, t)
            );
            let decoded = decode_mathematical_certificate(&bytes).unwrap();
            let actual = ProofTerm::Mathematical {
                type_identity: "tiny".into(),
                certificate: bytes.clone(),
            };
            let result = verify_mathematical_proof_actual(
                &actual,
                "tiny",
                &frame(t, t),
                &BTreeSet::new(),
                &mut Budget::default(),
            );
            assert_eq!(result.is_ok(), (w == 11 || w == 12) && t == 10);
            assert_eq!(arena.get(wh), decoded.arena.get(decoded.certificate.term));
            assert_eq!(
                arena.get(th),
                decoded.arena.get(decoded.certificate.expected)
            );
            if w == t {
                let shared = MathematicalCertificate::closed(vec![], wh, wh);
                assert_eq!(
                    encode_mathematical_certificate(&arena, &shared).unwrap(),
                    bytes
                );
            }
        }
    }

    let receipt = ProofTerm::Mathematical {
        type_identity: "tiny".into(),
        certificate: frame(11, 10),
    };
    let verdict = |key: Vec<u8>| {
        verify_mathematical_proof_actual(
            &receipt,
            "tiny",
            &key,
            &BTreeSet::new(),
            &mut Budget::default(),
        )
        .err()
    };
    assert!(verdict(frame(10, 10)).is_none());
    assert!(matches!(
        verdict(frame(21, 21)),
        Some(Error::KernelCarrierMismatch)
    ));
    let mut wrong_root = frame(10, 10);
    *wrong_root.last_mut().unwrap() = 1;
    assert!(matches!(
        verdict(wrong_root),
        Some(Error::KernelCarrierMismatch)
    ));
    let mut trailing = frame(11, 10);
    trailing.push(0);
    assert!(decode_mathematical_certificate(&trailing).is_err());
    // A compound witness can legitimately use the same tiny statement key.
    let two = arena.insert(Term::Two);
    let variable = arena.insert(Term::Variable(0));
    let identity = arena.insert(Term::Lambda {
        domain: two,
        body: variable,
    });
    let zero = arena.insert(Term::TwoZero);
    let witness = arena.insert(Term::Apply {
        function: identity,
        argument: zero,
    });
    let compound = MathematicalCertificate::closed(vec![], witness, two);
    let bytes = encode_mathematical_certificate(&arena, &compound).unwrap();
    assert!(bytes.len() > 36);
    let proof = ProofTerm::Mathematical {
        type_identity: "tiny".into(),
        certificate: bytes,
    };
    assert!(
        verify_mathematical_proof_actual(
            &proof,
            "tiny",
            &frame(10, 10),
            &BTreeSet::new(),
            &mut Budget::default()
        )
        .is_ok()
    );
    // The key reads the caller's expected type and ignores its proof slot.
    // Here that slot belongs to the producer and lies outside the caller's arena.
    let mut caller = TermArena::new();
    let domain = caller.insert(Term::Two);
    let expected = caller.insert(Term::Pi {
        domain,
        codomain: domain,
    });
    assert!(identity.arena_index() as usize >= caller.len());
    let request = MathematicalCertificate::closed(vec![], identity, expected);
    let key = mathematical_carrier_key(&caller, &request).unwrap();
    let producer_type = arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    let identity_receipt = MathematicalCertificate::closed(vec![], identity, producer_type);
    let actual = ProofTerm::Mathematical {
        type_identity: "identity".into(),
        certificate: encode_mathematical_certificate(&arena, &identity_receipt).unwrap(),
    };
    assert!(
        verify_mathematical_proof_actual(
            &actual,
            "identity",
            &key,
            &BTreeSet::new(),
            &mut Budget::default()
        )
        .is_ok()
    );
    let empty = caller.insert(Term::Empty);
    let changed = caller.insert(Term::Pi {
        domain,
        codomain: empty,
    });
    let key = mathematical_carrier_key(
        &caller,
        &MathematicalCertificate::closed(vec![], identity, changed),
    )
    .unwrap();
    assert!(matches!(
        verify_mathematical_proof_actual(
            &actual,
            "identity",
            &key,
            &BTreeSet::new(),
            &mut Budget::default()
        ),
        Err(Error::KernelCarrierMismatch)
    ));
    println!("Tiny keys: all 16 wire shapes, four shared roots and receiver controls matched.");
}
