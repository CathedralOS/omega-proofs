use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    check_type,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError, encode_mathematical_certificate, mathematical_carrier_key,
    verify_mathematical_proof_actual,
};

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Atom {
    Bool,
    Zero,
    One,
    Empty,
    Type(u32),
    Strict(u32),
}

impl Atom {
    fn syntax(self) -> Term {
        match self {
            Self::Bool => Term::Two,
            Self::Zero => Term::TwoZero,
            Self::One => Term::TwoOne,
            Self::Empty => Term::Empty,
            Self::Type(n) => Term::Sort(Sort::Type(Level::Constant(n))),
            Self::Strict(n) => Term::Sort(Sort::Strict(Level::Constant(n))),
        }
    }

    fn declared_type(self) -> Option<Self> {
        match self {
            Self::Bool => Some(Self::Type(0)),
            Self::Zero | Self::One => Some(Self::Bool),
            Self::Empty => Some(Self::Strict(0)),
            Self::Type(n) | Self::Strict(n) => n.checked_add(1).map(Self::Type),
        }
    }

    fn small(self) -> bool {
        match self {
            Self::Type(n) | Self::Strict(n) => n <= 2,
            _ => true,
        }
    }
}

fn check_declaration_formation() {
    for (ty, body) in [
        (Atom::Bool, None),
        (Atom::Zero, None),
        (Atom::Bool, Some(Atom::One)),
        (Atom::Bool, Some(Atom::Empty)),
    ] {
        let build = |arena: &mut TermArena| {
            let ty = arena.insert(ty.syntax());
            let declaration = match body {
                Some(b) => Declaration::definition(0, ty, arena.insert(b.syntax())),
                None => Declaration::assumption(0, ty),
            };
            let proof = arena.insert(Term::TwoZero);
            let expected = arena.insert(Term::Two);
            MathematicalCertificate::with_signature(vec![declaration], vec![], proof, expected)
        };
        let mut caller = TermArena::new();
        caller.insert(Term::TwoOne);
        let request = build(&mut caller);
        let key = mathematical_carrier_key(&caller, &request).unwrap();
        let mut incoming = TermArena::new();
        let certificate = build(&mut incoming);
        let actual = ProofTerm::Mathematical {
            type_identity: "ground".into(),
            certificate: encode_mathematical_certificate(&incoming, &certificate).unwrap(),
        };
        let verdict = verify_mathematical_proof_actual(
            &actual,
            "ground",
            &key,
            &BTreeSet::new(),
            &mut Budget::default(),
        );
        let expected = match (ty, body) {
            (Atom::Zero, None) => matches!(
                verdict,
                Err(MathematicalProofActualError::Kernel(
                    CoreError::NotASort { .. }
                ))
            ),
            (Atom::Bool, Some(Atom::Empty)) => matches!(
                verdict,
                Err(MathematicalProofActualError::Kernel(
                    CoreError::TypeMismatch { .. }
                ))
            ),
            _ => verdict.is_ok(),
        };
        assert!(
            expected,
            "declaration {ty:?} with body {body:?}: {verdict:?}"
        );
    }
    println!("4 ordinary declarations checked with the same final theorem");
}

fn main() {
    // The two queries have identical syntax. Repeating one physical handle
    // lets the second inference reuse the type already allocated for it.
    let allocations = |same_handle| {
        let mut arena = TermArena::new();
        let left = arena.insert(Term::Two);
        let separate = arena.insert(Term::Two);
        let right = if same_handle { left } else { separate };
        let before = arena.len();
        let result = check_type(
            &mut arena,
            &Context::empty(),
            left,
            right,
            &mut Budget::default(),
        );
        assert!(matches!(result, Err(CoreError::TypeMismatch { .. })));
        arena.len() - before
    };
    assert_eq!(allocations(true) + 1, allocations(false));
    println!("Reusing the Boolean type handle saved one inferred row and preserved the refusal");
    check_declaration_formation();
    let mut atoms = vec![Atom::Bool, Atom::Zero, Atom::One, Atom::Empty];
    for n in [0, 1, 2, u32::MAX - 2, u32::MAX - 1, u32::MAX] {
        atoms.extend([Atom::Type(n), Atom::Strict(n)]);
    }
    let keys: Vec<_> = atoms
        .iter()
        .map(|atom| {
            let mut caller = TermArena::new();
            caller.insert(Term::Sort(Sort::Type(Level::Constant(17))));
            let expected = caller.insert(atom.syntax());
            let request =
                MathematicalCertificate::with_signature(vec![], vec![], expected, expected);
            mathematical_carrier_key(&caller, &request).unwrap()
        })
        .collect();
    let mut accepted = 0;
    let mut compared = 0;
    for &term in &atoms {
        for (i, &expected) in atoms.iter().enumerate() {
            let mut incoming = TermArena::new();
            let proof = incoming.insert(term.syntax());
            let ty = incoming.insert(expected.syntax());
            let certificate = MathematicalCertificate::with_signature(vec![], vec![], proof, ty);
            let actual = ProofTerm::Mathematical {
                type_identity: "ground".into(),
                certificate: encode_mathematical_certificate(&incoming, &certificate).unwrap(),
            };
            let refusal = |key: &[u8]| {
                verify_mathematical_proof_actual(
                    &actual,
                    "ground",
                    key,
                    &BTreeSet::new(),
                    &mut Budget::default(),
                )
                .err()
            };
            let error = refusal(&keys[i]);
            let result = error.is_none();
            let derivable = term.declared_type() == Some(expected);
            assert!(!result || derivable, "accepted {term:?} at {expected:?}");
            if term.small() && expected.small() {
                assert_eq!(result, derivable, "checking {term:?} at {expected:?}");
            } else if derivable {
                assert!(
                    matches!(
                        error,
                        Some(MathematicalProofActualError::Kernel(
                            CoreError::LevelOverflow
                        ))
                    ),
                    "unexpected verdict for {term:?} at {expected:?}: {error:?}"
                );
            }
            assert!(
                matches!(
                    refusal(&keys[(i + 1) % keys.len()]),
                    Some(MathematicalProofActualError::KernelCarrierMismatch)
                ),
                "retargeted {term:?} at {expected:?}"
            );
            compared += 1;
            accepted += usize::from(result);
        }
    }
    assert!(accepted > 0 && accepted < compared);
    println!(
        "{compared} matching keys, {compared} retargeted refusals, {accepted} accepted valid judgments"
    );
}
