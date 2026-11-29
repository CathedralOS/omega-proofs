use super::{
    CoreError, Error, Term, TermArena, TermHandle, call, decision_error, lambda, nested, pi,
    universe,
};

// A and B are distinct type parameters. An open argument is either A itself
// or the function type A → A. Both mention the caller across intervening binders.
fn open_argument(a: &mut TermArena, outer: u32, compound: bool) -> TermHandle {
    let domain = a.insert(Term::Variable(outer));
    if compound {
        let codomain = a.insert(Term::Variable(outer + 1));
        pi(a, domain, codomain)
    } else {
        domain
    }
}
fn open_application(a: &mut TermArena, n: u32, outer: u32, compound: bool) -> TermHandle {
    let function = nested(a, n);
    let argument = open_argument(a, outer, compound);
    let body = call(a, function, argument);
    let ty = a.insert(universe());
    let inner = lambda(a, ty, body);
    lambda(a, ty, inner)
}
fn open_application_type(a: &mut TermArena, n: u32, compound: bool) -> TermHandle {
    let mut body = open_argument(a, n + 1, compound);
    for depth in (0..n).rev() {
        let domain = open_argument(a, depth + 1, compound);
        body = pi(a, domain, body);
    }
    let ty = a.insert(universe());
    let inner = pi(a, ty, body);
    pi(a, ty, inner)
}
fn shared_scopes() {
    let mut a = TermArena::new();
    let zero = a.insert(Term::Variable(0));
    let one = a.insert(Term::Variable(1));
    // The same variable is free in the domain and bound in the codomain.
    let shared = pi(&mut a, zero, zero);
    let body = pi(&mut a, zero, one);
    let actual = mathematical_kernel::substitute(&mut a, body, shared);
    let Term::Pi { domain, codomain } = a.get(actual) else {
        panic!("expected the two occurrences in the body")
    };
    assert_eq!(domain, shared);
    let Term::Pi { domain, codomain } = a.get(codomain) else {
        panic!("expected the replacement lifted under the binder")
    };
    assert_eq!(a.get(domain), Term::Variable(1));
    assert_eq!(codomain, zero);

    let actual = mathematical_kernel::substitute(&mut a, shared, shared);
    assert_eq!(
        a.get(actual),
        Term::Pi {
            domain: shared,
            codomain: zero
        }
    );
}

pub(super) fn check() {
    shared_scopes();
    for n in [1, 6] {
        for compound in [false, true] {
            let goal = |a: &mut TermArena| open_application_type(a, n, compound);
            assert!(decision_error(|a| open_application(a, n, 1, compound), goal).is_none());
            assert!(matches!(
                decision_error(|a| open_application(a, n, 0, compound), goal),
                Some(Error::Kernel(CoreError::TypeMismatch { .. }))
            ));
        }
    }
    println!("Open replacements: 8 public receiver decisions matched.");
}
