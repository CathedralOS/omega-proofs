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

fn decision(
    term: impl FnOnce(&mut TermArena) -> TermHandle,
    goal: impl Fn(&mut TermArena) -> TermHandle,
) -> Result<(), Error> {
    decision_for(term, &goal, &goal)
}

fn decision_for(
    term: impl FnOnce(&mut TermArena) -> TermHandle,
    goal: impl FnOnce(&mut TermArena) -> TermHandle,
    wanted: impl FnOnce(&mut TermArena) -> TermHandle,
) -> Result<(), Error> {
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

fn main() {
    let id = |a: &mut TermArena| plain(a, Term::Two, Term::Variable(0));
    let id_type = |a: &mut TermArena| arrow(a, Term::Two, Term::Two);
    assert!(decision(id, id_type).is_ok());
    assert!(matches!(
        decision_for(id, id_type, |a| arrow(a, Term::Two, Term::Empty)),
        Err(Error::KernelCarrierMismatch)
    ));
    assert!(matches!(
        decision(id, |a| arrow(a, Term::Empty, Term::Two)),
        Err(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        decision(id, |a| arrow(a, Term::Two, Term::Empty)),
        Err(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    assert!(matches!(
        decision(|a| plain(a, Term::Two, Term::Variable(1)), id_type),
        Err(Error::Kernel(CoreError::UnboundVariable {
            index: 1,
            context_depth: 1
        }))
    ));
    assert!(matches!(
        decision(id, |a| arrow(a, Term::TwoZero, Term::Two)),
        Err(Error::Kernel(CoreError::NotASort { .. }))
    ));
    assert!(decision(|a| plain(a, Term::Two, Term::TwoOne), id_type).is_ok());
    let applied = |a: &mut TermArena| {
        let f = id(a);
        let x = a.insert(Term::TwoOne);
        call(a, f, x)
    };
    assert!(decision(applied, |a| a.insert(Term::Two)).is_ok());
    assert!(matches!(
        decision_for(applied, |a| a.insert(Term::Two), |a| a.insert(Term::Empty)),
        Err(Error::KernelCarrierMismatch)
    ));
    assert!(matches!(
        decision(applied, |a| a.insert(Term::Empty)),
        Err(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    for n in [1, 2, 6, 17] {
        // The receipt still promises the original nested codomain.
        assert!(matches!(
            decision_for(
                |a| partial(a, n, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Empty),
            ),
            Err(Error::KernelCarrierMismatch)
        ));
        assert!(decision(|a| nested(a, n), |a| parameter_type(a, n)).is_ok());
        assert!(
            decision(
                |a| partial(a, n, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Two)
            )
            .is_ok()
        );
        // Empty lives in Strict₀, while this lambda quantifies over Type₀.
        let strict_argument = decision(
            |a| partial(a, n, Term::Empty),
            |a| closed_arrows(a, n, Term::Empty, Term::Empty),
        );
        assert!(
            matches!(
                strict_argument,
                Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
            ),
            "depth {n}: {strict_argument:?}"
        );
        assert!(matches!(
            decision(
                |a| partial(a, n, Term::Two),
                |a| closed_arrows(a, n, Term::Two, Term::Empty)
            ),
            Err(Error::Kernel(CoreError::TypeMismatch { .. }))
        ));
        assert!(decision(|a| apply_all(a, n, false), |a| a.insert(Term::Two)).is_ok());
        assert!(matches!(
            decision(|a| apply_all(a, n, true), |a| a.insert(Term::Two)),
            Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
        ));
    }
    open_arguments::check();
    println!("Direct and nested lambda applications: 38 public receiver decisions matched.");
}
