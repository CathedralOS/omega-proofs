use mathematical_kernel::{
    Budget, Context, CoreError, Level, Sort, Term, TermArena, TermHandle, convertible, infer_type,
    weak_head_normalize,
};

fn key(h: TermHandle) -> String {
    format!("{}:{}", h.arena_index(), h.generation())
}

fn example(strict: bool) {
    let mut arena = TermArena::new();
    let sort = if strict {
        Sort::Strict(Level::Constant(0))
    } else {
        Sort::Type(Level::Constant(0))
    };
    let base = arena.insert(Term::Sort(sort.clone()));
    let high = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let right = arena.insert(Term::Variable(0));
    let left = arena.insert(Term::Variable(1));
    let carrier = arena.insert(Term::Variable(2));
    let id = arena.insert(Term::Lambda {
        domain: high,
        body: right,
    });
    let redex = arena.insert(Term::Apply {
        function: id,
        argument: base,
    });
    // P : (λX. X) U, x : P, y : P. The two comparisons differ only in U.
    let context = Context::empty().extend(redex).extend(right).extend(left);
    let budget = &mut Budget::default();
    let inferred = infer_type(&mut arena, &context, carrier, budget).unwrap();
    let Term::Apply { function, argument } = arena.get(inferred) else {
        panic!("expected an unreduced carrier type")
    };
    assert_eq!(
        arena.get(function),
        Term::Lambda {
            domain: high,
            body: right
        }
    );
    assert_eq!(argument, base);
    let saved = weak_head_normalize(&mut arena, context.signature(), inferred, budget).unwrap();
    assert_eq!(arena.get(saved), Term::Sort(sort));
    assert_ne!(saved, inferred);
    assert_eq!(
        convertible(
            &mut arena,
            &context,
            left,
            right,
            carrier,
            &mut Budget::default()
        ),
        Ok(strict)
    );
    assert!(matches!(
        convertible(&mut arena, &context, left, carrier, carrier, &mut Budget::default()),
        Err(CoreError::TypeMismatch{expected,..}) if expected == carrier
    ));
    println!(
        "strict carrier {} {} {} {} {} {}",
        strict,
        key(left),
        key(right),
        key(carrier),
        key(inferred),
        key(saved)
    );
}

fn main() {
    example(true);
    example(false);
}
