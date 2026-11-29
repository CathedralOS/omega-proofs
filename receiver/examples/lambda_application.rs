use mathematical_kernel::{
    Budget, CoreError, Level, MathematicalCertificate, Sort, Term, TermArena,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

fn ty(strict: bool, n: u32) -> Term {
    let level = Level::Constant(n);
    Term::Sort(if strict {
        Sort::Strict(level)
    } else {
        Sort::Type(level)
    })
}
fn read_error(
    domain: Term,
    body: Term,
    argument: Term,
    expected: Term,
    requested: Term,
) -> Option<Error> {
    let mut arena = TermArena::new();
    let domain = arena.insert(domain);
    let body = arena.insert(body);
    let function = arena.insert(Term::Lambda { domain, body });
    let argument = arena.insert(argument);
    let term = arena.insert(Term::Apply { function, argument });
    let goal = arena.insert(expected);
    let proof = MathematicalCertificate::closed(vec![], term, goal);
    let actual = ProofTerm::Mathematical {
        type_identity: "lambda-application".into(),
        certificate: encode_mathematical_certificate(&arena, &proof).unwrap(),
    };
    let mut caller = TermArena::new();
    let goal = caller.insert(requested);
    let request = MathematicalCertificate::closed(vec![], goal, goal);
    let key = mathematical_carrier_key(&caller, &request).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "lambda-application",
        &key,
        &BTreeSet::new(),
        &mut Budget::default(),
    )
    .err()
}

fn main() {
    for value in [Term::TwoZero, Term::TwoOne] {
        assert!(
            read_error(
                Term::Two,
                Term::Variable(0),
                value.clone(),
                Term::Two,
                Term::Two
            )
            .is_none()
        );
        assert!(matches!(
            read_error(
                Term::Two,
                Term::Variable(0),
                value.clone(),
                Term::Empty,
                Term::Empty
            ),
            Some(Error::Kernel(CoreError::TypeMismatch { .. }))
        ));
        assert!(matches!(
            read_error(
                Term::Two,
                Term::Variable(0),
                value.clone(),
                Term::Two,
                Term::Empty
            ),
            Some(Error::KernelCarrierMismatch)
        ));
        assert!(read_error(Term::Two, Term::Empty, value, ty(true, 0), ty(true, 0)).is_none());
    }
    for n in [0, 3, 19] {
        for strict in [false, true] {
            assert!(
                read_error(
                    ty(false, n + 1),
                    Term::Variable(0),
                    ty(strict, n),
                    ty(false, n + 1),
                    ty(false, n + 1)
                )
                .is_none()
            );
            assert!(matches!(
                read_error(
                    ty(false, n + 1),
                    Term::Variable(0),
                    ty(strict, n),
                    ty(strict, n),
                    ty(strict, n)
                ),
                Some(Error::Kernel(CoreError::TypeMismatch { .. }))
            ));
        }
    }
    assert!(matches!(
        read_error(
            Term::Two,
            Term::Variable(1),
            Term::TwoZero,
            Term::Two,
            Term::Two
        ),
        Some(Error::Kernel(CoreError::UnboundVariable {
            index: 1,
            context_depth: 1
        }))
    ));
    assert!(matches!(
        read_error(
            Term::Two,
            Term::Variable(0),
            Term::Two,
            Term::Two,
            Term::Two
        ),
        Some(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
    ));
    assert!(matches!(
        read_error(
            Term::TwoZero,
            Term::Variable(0),
            Term::TwoZero,
            Term::Two,
            Term::Two
        ),
        Some(Error::Kernel(CoreError::NotASort { .. }))
    ));
    println!("Lambda-headed applications: 23 public receiver decisions matched.");
}
