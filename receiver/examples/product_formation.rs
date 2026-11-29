use mathematical_kernel::{
    Budget, CoreError, Level, MathematicalCertificate, Sort, Term, TermArena,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

fn sort(strict: bool, n: u32) -> Term {
    let l = Level::Constant(n);
    Term::Sort(if strict {
        Sort::Strict(l)
    } else {
        Sort::Type(l)
    })
}

fn refusal(sigma: bool, domain: Term, fiber: Term, goal: Term, other_key: bool) -> Option<Error> {
    let mut arena = TermArena::new();
    let d = arena.insert(domain);
    let c = arena.insert(fiber);
    let t = arena.insert(if sigma {
        Term::Sigma {
            domain: d,
            codomain: c,
        }
    } else {
        Term::Pi {
            domain: d,
            codomain: c,
        }
    });
    let g = arena.insert(goal.clone());
    let cert = MathematicalCertificate::closed(vec![], t, g);
    let actual = ProofTerm::Mathematical {
        type_identity: "formation".into(),
        certificate: encode_mathematical_certificate(&arena, &cert).unwrap(),
    };
    let mut caller = TermArena::new();
    let expected = caller.insert(if other_key { Term::Empty } else { goal });
    let chosen = MathematicalCertificate::closed(vec![], expected, expected);
    let key = mathematical_carrier_key(&caller, &chosen).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "formation",
        &key,
        &BTreeSet::new(),
        &mut Budget::default(),
    )
    .err()
}

fn main() {
    for sigma in [false, true] {
        for n in [0, 3, 19] {
            let strict_goal = !sigma;
            assert!(
                refusal(
                    sigma,
                    sort(true, n),
                    Term::Variable(0),
                    sort(strict_goal, n + 1),
                    false
                )
                .is_none()
            );
            assert!(matches!(
                refusal(
                    sigma,
                    sort(true, n),
                    Term::Variable(0),
                    sort(!strict_goal, n + 1),
                    false
                ),
                Some(Error::Kernel(CoreError::TypeMismatch { .. }))
            ));
        }
    }
    assert!(refusal(false, Term::Empty, sort(false, 7), sort(false, 8), false).is_none());
    assert!(refusal(true, Term::Empty, Term::Empty, sort(true, 0), false).is_none());
    assert!(matches!(
        refusal(
            false,
            sort(false, 0),
            Term::Variable(1),
            sort(false, 1),
            false
        ),
        Some(Error::Kernel(CoreError::UnboundVariable {
            index: 1,
            context_depth: 1
        }))
    ));
    assert!(matches!(
        refusal(false, Term::Two, Term::Variable(0), sort(false, 0), false),
        Some(Error::Kernel(CoreError::NotASort { .. }))
    ));
    assert!(matches!(
        refusal(false, Term::TwoZero, Term::Two, sort(false, 0), false),
        Some(Error::Kernel(CoreError::NotASort { .. }))
    ));
    assert!(matches!(
        refusal(
            false,
            sort(false, 0),
            Term::Variable(0),
            sort(false, 1),
            true
        ),
        Some(Error::KernelCarrierMismatch)
    ));
    println!("Dependent formation: 18 public receiver decisions matched.");
}
