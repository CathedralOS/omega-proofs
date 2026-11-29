use super::*;

pub(super) fn run() {
    check_lambda_with_convertible_annotation();
    let mut arena = TermArena::new();
    let [u0, u1] = [0, 1].map(|n| arena.insert(Term::Sort(Sort::Type(Level::Constant(n)))));
    let [sort_alias, a, f] = [0, 1, 2].map(|declaration| {
        arena.insert(Term::Constant {
            declaration,
            levels: vec![],
        })
    });
    let function_type = arena.insert(Term::Pi {
        domain: a,
        codomain: a,
    });
    let decls = [
        Declaration::definition(0, u1, u0),
        Declaration::assumption(0, sort_alias),
        Declaration::assumption(0, function_type),
    ];
    let signature = check_signature(&mut arena, &decls, &mut Budget::default()).unwrap();
    let ctx = Context::empty().with_signature(signature);
    let var = arena.insert(Term::Variable(0));
    let app = arena.insert(Term::Apply {
        function: f,
        argument: var,
    });
    let lam = arena.insert(Term::Lambda {
        domain: a,
        body: app,
    });
    let actual = infer_type(&mut arena, &ctx, lam, &mut Budget::default()).unwrap();
    assert!(
        matches!(arena.get(actual), Term::Pi { domain,codomain } if domain == a && codomain == a)
    );
    // This fresh arena never frees a row. Read the allocations from this
    // inference before another public call can allocate the same universe.
    let mut allocated = Vec::new();
    for slot in lam.arena_index() + 1..actual.arena_index() {
        let h = TermHandle::from_parts(slot, lam.generation());
        if let Term::Sort(Sort::Type(Level::Constant(l))) = arena.get(h) {
            allocated.push((l, h));
        }
    }
    let [(0, carrier), (1, carrier_type)] = allocated[..] else {
        panic!("unexpected comparison allocations: {allocated:?}")
    };
    assert_ne!(carrier, u0);
    assert_ne!(carrier_type, u1);
    let inside = ctx.extend(a);
    let infer =
        |arena: &mut TermArena, h| infer_type(arena, &inside, h, &mut Budget::default()).unwrap();
    for (subject, expected) in [
        (var, a),
        (f, function_type),
        (a, sort_alias),
        (sort_alias, u1),
        (app, a),
    ] {
        assert_eq!(infer(&mut arena, subject), expected);
    }
    mathematical_kernel::check_type(&mut arena, &ctx, lam, function_type, &mut Budget::default())
        .unwrap();
    let wrong = arena.insert(Term::Pi {
        domain: a,
        codomain: sort_alias,
    });
    let failure =
        mathematical_kernel::check_type(&mut arena, &ctx, lam, wrong, &mut Budget::default())
            .unwrap_err();
    assert!(
        matches!(failure, CoreError::TypeMismatch {expected,actual} if expected == sort_alias && actual == a)
    );
    let pi_result = infer_type(&mut arena, &ctx, function_type, &mut Budget::default()).unwrap();
    assert!(matches!(
        arena.get(pi_result),
        Term::Sort(Sort::Type(Level::Constant(0)))
    ));
    let unbound = arena.insert(Term::Variable(99));
    let bad_callee = arena.insert(Term::Apply {
        function: a,
        argument: unbound,
    });
    assert!(matches!(
        infer_type(&mut arena, &inside, bad_callee, &mut Budget::default()),
        Err(CoreError::NotAFunction {function,actual_type}) if function == a && actual_type == u0
    ));
    let bad_argument = arena.insert(Term::Apply {
        function: f,
        argument: f,
    });
    assert!(matches!(
        infer_type(&mut arena, &inside, bad_argument, &mut Budget::default()),
        Err(CoreError::ArgumentTypeMismatch {expected,actual}) if expected == a && actual == function_type
    ));
    println!("physical case inferenceTree");
    let mut seen = Vec::new();
    for h in [
        u0,
        u1,
        sort_alias,
        a,
        f,
        function_type,
        var,
        app,
        lam,
        actual,
        wrong,
    ] {
        emit(&arena, h, &mut seen);
    }
    emit(&arena, carrier, &mut seen);
    emit(&arena, carrier_type, &mut seen);
    emit(&arena, pi_result, &mut seen);
    emit(&arena, bad_argument, &mut seen);
    emit_declarations(&decls);
    println!(
        "physical roots {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
        key(u0),
        key(u1),
        key(sort_alias),
        key(a),
        key(f),
        key(function_type),
        key(var),
        key(app),
        key(lam),
        key(actual),
        key(wrong),
        key(carrier),
        key(carrier_type),
        key(pi_result),
        key(bad_argument)
    );
}

// The submitted lambda writes an alias for Type 0 in its binder. The expected
// Pi uses Type 0 directly, so checking the annotation requires conversion.
fn check_lambda_with_convertible_annotation() {
    let mut arena = TermArena::new();
    let [small, large] = [0, 1].map(|l| arena.insert(Term::Sort(Sort::Type(Level::Constant(l)))));
    let decls = vec![Declaration::definition(0, large, small)];
    let alias = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![],
    });
    let bound = arena.insert(Term::Variable(0));
    let lambda = |body| Term::Lambda {
        domain: alias,
        body,
    };
    let identity = arena.insert(lambda(bound));
    let wrong = arena.insert(lambda(small));
    let goal = arena.insert(Term::Pi {
        domain: small,
        codomain: small,
    });
    assert!(!arena.structurally_equal(alias, small));
    let signature = check_signature(&mut arena, &decls, &mut Budget::default()).unwrap();
    let ctx = Context::empty().with_signature(signature);
    let marker = arena.insert(Term::Variable(0));
    mathematical_kernel::check_type(&mut arena, &ctx, identity, goal, &mut Budget::default())
        .unwrap();
    let end = arena.insert(Term::Variable(0));
    for slot in marker.arena_index() + 1..end.arena_index() {
        let h = TermHandle::from_parts(slot, marker.generation());
        assert!(!matches!(arena.get(h), Term::Pi { .. }));
    }
    let cert = |w| MathematicalCertificate::with_signature(decls.clone(), vec![], w, goal);
    verify_mathematical_certificate(&mut arena, &cert(identity), &mut Budget::default()).unwrap();
    let err = verify_mathematical_certificate(&mut arena, &cert(wrong), &mut Budget::default())
        .unwrap_err();
    assert!(matches!(err, CoreError::TypeMismatch { expected, actual }
        if expected == small && arena.structurally_equal(actual, large)));
    println!(
        "lambda certificate: converted the written domain, allocated no Pi during check, refused the wrong body"
    );
}
