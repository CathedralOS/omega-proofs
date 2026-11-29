use mathematical_kernel::{
    Budget, CoreError, Level, MathematicalCertificate, Sort, Term, TermArena, TermHandle,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

fn universe() -> Term {
    Term::Sort(Sort::Type(Level::Constant(0)))
}
fn pi(a: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
    a.insert(Term::Pi { domain, codomain })
}
fn lambda(a: &mut TermArena, domain: TermHandle, body: TermHandle) -> TermHandle {
    a.insert(Term::Lambda { domain, body })
}
fn call(a: &mut TermArena, function: TermHandle, argument: TermHandle) -> TermHandle {
    a.insert(Term::Apply { function, argument })
}

fn decision_error(
    term: impl FnOnce(&mut TermArena) -> TermHandle,
    goal: impl Fn(&mut TermArena) -> TermHandle,
) -> Option<Error> {
    decision_error_for(term, &goal, &goal)
}

fn decision_error_for(
    term: impl FnOnce(&mut TermArena) -> TermHandle,
    goal: impl FnOnce(&mut TermArena) -> TermHandle,
    wanted: impl FnOnce(&mut TermArena) -> TermHandle,
) -> Option<Error> {
    let mut a = TermArena::new();
    let w = term(&mut a);
    let g = goal(&mut a);
    let c = MathematicalCertificate::closed(vec![], w, g);
    let actual = ProofTerm::Mathematical {
        type_identity: "nested-lambda".into(),
        certificate: encode_mathematical_certificate(&a, &c).unwrap(),
    };
    let mut caller = TermArena::new();
    caller.insert(Term::TwoOne);
    let g = wanted(&mut caller);
    let request = MathematicalCertificate::closed(vec![], g, g);
    let key = mathematical_carrier_key(&caller, &request).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "nested-lambda",
        &key,
        &BTreeSet::new(),
        &mut Budget::default(),
    )
    .err()
}

fn plain(a: &mut TermArena, d: Term, b: Term) -> TermHandle {
    let d = a.insert(d);
    let b = a.insert(b);
    lambda(a, d, b)
}
fn arrow(a: &mut TermArena, d: Term, b: Term) -> TermHandle {
    let d = a.insert(d);
    let b = a.insert(b);
    pi(a, d, b)
}
// The type A is one binder farther away at each step. The last argument has
// type A and is returned unchanged.
fn nested(a: &mut TermArena, n: u32) -> TermHandle {
    let mut body = a.insert(Term::Variable(0));
    for depth in (0..n).rev() {
        let domain = a.insert(Term::Variable(depth));
        body = lambda(a, domain, body);
    }
    let d = a.insert(universe());
    lambda(a, d, body)
}
fn parameter_type(a: &mut TermArena, n: u32) -> TermHandle {
    let mut body = a.insert(Term::Variable(n));
    for depth in (0..n).rev() {
        let domain = a.insert(Term::Variable(depth));
        body = pi(a, domain, body);
    }
    let d = a.insert(universe());
    pi(a, d, body)
}
fn closed_arrows(a: &mut TermArena, n: u32, d: Term, final_type: Term) -> TermHandle {
    let domain = a.insert(d);
    let mut t = a.insert(final_type);
    for _ in 0..n {
        t = pi(a, domain, t);
    }
    t
}
fn partial(a: &mut TermArena, n: u32, ty: Term) -> TermHandle {
    let f = nested(a, n);
    let x = a.insert(ty);
    call(a, f, x)
}
fn apply_all(a: &mut TermArena, n: u32, wrong_last: bool) -> TermHandle {
    let mut f = partial(a, n, Term::Two);
    for i in 0..n {
        let t = if wrong_last && i + 1 == n {
            Term::Two
        } else if i % 2 == 0 {
            Term::TwoZero
        } else {
            Term::TwoOne
        };
        let x = a.insert(t);
        f = call(a, f, x);
    }
    f
}
#[path = "support/open_arguments.rs"]
mod open_arguments;

fn universal_lambda_decisions() {
    for level in [0, 2] {
        let domain = Term::Sort(Sort::Type(Level::Constant(level)));
        let goal = |a: &mut TermArena| arrow(a, domain.clone(), Term::Variable(0));
        for body in [
            Term::Variable(0),
            Term::Two,
            Term::TwoZero,
            Term::TwoOne,
            Term::Empty,
            domain.clone(),
            Term::Sort(Sort::Strict(Level::Constant(level))),
        ] {
            let result = decision_error(|a| plain(a, domain.clone(), body.clone()), goal);
            assert!(
                matches!(result, Some(Error::Kernel(CoreError::TypeMismatch { .. }))),
                "level {level}, body {body:?}: {result:?}"
            );
        }
        assert!(matches!(
            decision_error(|a| plain(a, domain.clone(), Term::Variable(1)), goal),
            Some(Error::Kernel(CoreError::UnboundVariable {
                index: 1,
                context_depth: 1
            }))
        ));
    }
    let overflow = Term::Sort(Sort::Type(Level::Constant(u32::MAX)));
    assert!(matches!(
        decision_error(
            |a| plain(a, overflow.clone(), Term::Variable(0)),
            |a| arrow(a, overflow.clone(), Term::Variable(0))
        ),
        Some(Error::Kernel(CoreError::LevelOverflow))
    ));
    println!("Universal lambda goals: 17 public receiver refusals matched.");
}

fn main() {
    let id = |a: &mut TermArena| plain(a, Term::Two, Term::Variable(0));
    let id_type = |a: &mut TermArena| arrow(a, Term::Two, Term::Two);
    assert!(decision_error(id, id_type).is_none());
    assert!(matches!(
        decision_error_for(id, id_type, |a| arrow(a, Term::Two, Term::Empty)),
        Some(Error::KernelCarrierMismatch)
    ));
    assert!(matches!(
        decision_error(id, |a| arrow(a, Term::Empty, Term::Two)),
        Some(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        decision_error(id, |a| arrow(a, Term::Two, Term::Empty)),
        Some(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        decision_error(|a| plain(a, Term::Two, Term::Variable(1)), id_type),
        Some(Error::Kernel(CoreError::UnboundVariable {
            index: 1,
            context_depth: 1
        }))
    ));
    assert!(matches!(
        decision_error(id, |a| arrow(a, Term::TwoZero, Term::Two)),
        Some(Error::Kernel(CoreError::NotASort { .. }))
    ));
    assert!(decision_error(|a| plain(a, Term::Two, Term::TwoOne), id_type).is_none());
    let applied = |a: &mut TermArena| {
        let f = id(a);
        let x = a.insert(Term::TwoOne);
        call(a, f, x)
    };
    assert!(decision_error(applied, |a| a.insert(Term::Two)).is_none());
    assert!(matches!(
        decision_error_for(applied, |a| a.insert(Term::Two), |a| a.insert(Term::Empty)),
        Some(Error::KernelCarrierMismatch)
    ));
    assert!(matches!(
        decision_error(applied, |a| a.insert(Term::Empty)),
        Some(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    for n in [1, 2, 6, 17] {
        // The receipt still promises the original nested codomain.
        assert!(matches!(
            decision_error_for(
                |a| partial(a, n, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Empty),
            ),
            Some(Error::KernelCarrierMismatch)
        ));
        assert!(decision_error(|a| nested(a, n), |a| parameter_type(a, n)).is_none());
        assert!(
            decision_error(
                |a| partial(a, n, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Two)
            )
            .is_none()
        );
        // Empty lives in Strict₀, while this lambda quantifies over Type₀.
        let strict_argument = decision_error(
            |a| partial(a, n, Term::Empty),
            |a| closed_arrows(a, n, Term::Empty, Term::Empty),
        );
        assert!(
            matches!(
                strict_argument,
                Some(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
            ),
            "depth {n}: {strict_argument:?}"
        );
        assert!(matches!(
            decision_error(
                |a| partial(a, n, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Empty)
            ),
            Some(Error::Kernel(CoreError::TypeMismatch { .. }))
        ));
        assert!(decision_error(|a| apply_all(a, n, false), |a| a.insert(Term::Two)).is_none());
        assert!(matches!(
            decision_error(|a| apply_all(a, n, true), |a| a.insert(Term::Two)),
            Some(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
        ));
    }
    open_arguments::check();
    universal_lambda_decisions();
    println!("Direct and nested lambda applications: 38 public receiver decisions matched.");
}
