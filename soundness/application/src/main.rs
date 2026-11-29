use mathematical_kernel::{Budget, Context, CoreError, Term, TermArena, TermHandle, infer_type};

fn infer_application(
    arena: &mut TermArena,
    function: TermHandle,
    argument: TermHandle,
) -> Result<TermHandle, CoreError> {
    let application = arena.insert(Term::Apply { function, argument });
    infer_type(
        arena,
        &Context::empty(),
        application,
        &mut Budget::new(1000),
    )
}

// The function returns reflexivity at its input. Its result type therefore
// contains the argument twice, making a swapped or forgotten substitution visible.
fn reflexivity_function(arena: &mut TermArena, domain: TermHandle) -> TermHandle {
    let bound = arena.insert(Term::Variable(0));
    let body = arena.insert(Term::Refl {
        ty: domain,
        value: bound,
    });
    arena.insert(Term::Lambda { domain, body })
}

fn assert_two_results(arena: &mut TermArena, domain: TermHandle, arguments: [TermHandle; 2]) {
    let function = reflexivity_function(arena, domain);
    let expected = arguments.map(|argument| {
        arena.insert(Term::Id {
            ty: domain,
            left: argument,
            right: argument,
        })
    });
    for (position, argument) in arguments.into_iter().enumerate() {
        let obtained = infer_application(arena, function, argument).unwrap();
        assert!(arena.structurally_equal(obtained, expected[position]));
        assert!(!arena.structurally_equal(obtained, expected[1 - position]));
    }
}

fn main() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    assert_two_results(&mut arena, two, [zero, one]);

    let sigma = arena.insert(Term::Sigma {
        domain: two,
        codomain: two,
    });
    let arguments = [(zero, one), (one, zero)]
        .map(|(first, second)| arena.insert(Term::Pair { first, second }));
    assert_two_results(&mut arena, sigma, arguments);

    let function = reflexivity_function(&mut arena, two);
    let Err(CoreError::ArgumentTypeMismatch { expected, .. }) =
        infer_application(&mut arena, function, two)
    else {
        panic!("expected the ordinary argument's type to differ from Two");
    };
    assert!(arena.structurally_equal(expected, two));
    let function = reflexivity_function(&mut arena, sigma);
    let bad_pair = arena.insert(Term::Pair {
        first: zero,
        second: two,
    });
    assert!(matches!(
        infer_application(&mut arena, function, bad_pair),
        Err(CoreError::TypeMismatch { .. })
    ));
    assert!(matches!(
        infer_application(&mut arena, zero, one),
        Err(CoreError::NotAFunction { .. })
    ));
    println!(
        "Pi application inferred argument-specific identity types for two ordinary and two pair arguments, and refused all three invalid applications."
    );
}
