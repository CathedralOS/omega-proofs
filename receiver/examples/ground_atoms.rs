use mathematical_kernel::{Budget, Level, MathematicalCertificate, Sort, Term, TermArena};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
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

fn main() {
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
            let check = |key: &[u8]| {
                verify_mathematical_proof_actual(
                    &actual,
                    "ground",
                    key,
                    &BTreeSet::new(),
                    &mut Budget::default(),
                )
                .is_ok()
            };
            let result = check(&keys[i]);
            let derivable = term.declared_type() == Some(expected);
            assert!(!result || derivable, "accepted {term:?} at {expected:?}");
            if term.small() && expected.small() {
                assert_eq!(result, derivable, "checking {term:?} at {expected:?}");
            }
            assert!(
                !check(&keys[(i + 1) % keys.len()]),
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
