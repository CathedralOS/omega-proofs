use mathematical_kernel::{Budget, Context, Level, Sort, Term, TermArena, TermHandle, infer_type};

fn pi(arena: &TermArena, handle: TermHandle) -> (TermHandle, TermHandle) {
    let Term::Pi { domain, codomain } = arena.get(handle) else {
        panic!("expected a dependent function type");
    };
    (domain, codomain)
}

// Inferring one pair visits the very same body under two different binders
// in the same driver. Both sibling functions and their inferred types are closed.
fn sibling_returns(
    arena: &mut TermArena,
    domains: [TermHandle; 2],
    body: TermHandle,
) -> [TermHandle; 2] {
    let [first, second] = domains.map(|domain| arena.insert(Term::Lambda { domain, body }));
    let pair = arena.insert(Term::Pair { first, second });
    let result = infer_type(arena, &Context::empty(), pair, &mut Budget::default()).unwrap();
    let Term::Sigma { domain, codomain } = arena.get(result) else {
        panic!("expected the pair's inferred type");
    };
    [domain, codomain].map(|function| pi(arena, function).1)
}

fn main() {
    let mut arena = TermArena::new();
    let domains = [0, 1].map(|i| arena.insert(Term::Sort(Sort::Type(Level::Constant(i)))));
    let local = arena.insert(Term::Variable(0));
    let identity = arena.insert(Term::Lambda {
        domain: local,
        body: local,
    });
    let polymorphic = arena.insert(Term::Lambda {
        domain: domains[0],
        body: identity,
    });
    let [left, right] = sibling_returns(&mut arena, domains, polymorphic);
    assert_eq!(left, right);
    let (sort, arrow) = pi(&arena, left);
    assert_eq!(sort, domains[0]);
    let (argument, result) = pi(&arena, arrow);
    assert_eq!(arena.get(argument), Term::Variable(0));
    assert_eq!(arena.get(result), Term::Variable(1));

    let [left, right] = sibling_returns(&mut arena, domains, local);
    assert_eq!(arena.get(left), arena.get(domains[0]));
    assert_eq!(arena.get(right), arena.get(domains[1]));
    println!(
        "Closed identity reused its dependent type handle; open variable followed each sibling binder."
    );
}
