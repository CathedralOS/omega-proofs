use mathematical_kernel::{Budget, Context, CoreError, Level, Sort, Term, TermArena, infer_type};

fn main() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let context = Context::empty();
    let high = arena.insert(Term::Sort(Sort::Type(Level::Constant(5))));
    let low = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let empty = arena.insert(Term::Empty);

    for (domain, codomain, sort) in [
        (high, low, Sort::Type(Level::Constant(6))),
        (low, high, Sort::Type(Level::Constant(6))),
        (high, empty, Sort::Strict(Level::Constant(6))),
    ] {
        let product = arena.insert(Term::Pi { domain, codomain });
        let result = infer_type(&mut arena, &context, product, &mut budget).unwrap();
        assert_eq!(arena.get(result), Term::Sort(sort));
    }

    // Under the second lambda, the first variable is the older binder.
    let outer = arena.insert(Term::Variable(1));
    let inner = arena.insert(Term::Lambda {
        domain: low,
        body: outer,
    });
    let lambda = arena.insert(Term::Lambda {
        domain: high,
        body: inner,
    });
    let result = infer_type(&mut arena, &context, lambda, &mut budget).unwrap();
    let Term::Pi { domain, codomain } = arena.get(result) else {
        panic!("expected the outer Pi")
    };
    assert_eq!(domain, high);
    assert_eq!(
        arena.get(codomain),
        Term::Pi {
            domain: low,
            codomain: high
        }
    );

    let bad = arena.insert(Term::TwoZero);
    let invalid = arena.insert(Term::Lambda {
        domain: bad,
        body: inner,
    });
    assert!(matches!(
        infer_type(&mut arena, &context, invalid, &mut budget),
        Err(CoreError::NotASort {term, ..}) if term == bad
    ));
}
