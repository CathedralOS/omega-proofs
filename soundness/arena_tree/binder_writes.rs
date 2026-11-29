fn binder_writes() {
    use mathematical_kernel::weak_head_normalize;

    let mut arena = TermArena::new();
    let [u1, u2, u3, u4] =
        [1, 2, 3, 4].map(|n| arena.insert(Term::Sort(Sort::Type(Level::Constant(n)))));
    let [little_alias, little, large_alias, large] = [0, 1, 2, 3].map(|declaration| {
        arena.insert(Term::Constant {
            declaration,
            levels: vec![],
        })
    });
    let rows = [
        Declaration::definition(0, u2, u1),
        Declaration::assumption(0, little_alias),
        Declaration::definition(0, u4, u3),
        Declaration::assumption(0, large_alias),
    ];
    let signature = check_signature(&mut arena, &rows, &mut Budget::default()).unwrap();
    let caller = Context::empty().with_signature(signature.clone());
    let small_type = infer_type(&mut arena, &caller, little, &mut Budget::default()).unwrap();
    let large_type = infer_type(
        &mut arena,
        &caller.extend(little),
        large,
        &mut Budget::default(),
    )
    .unwrap();
    let mut one = Budget::new(1);
    let small_head = weak_head_normalize(&mut arena, &signature, small_type, &mut one).unwrap();
    assert_eq!(one.remaining(), 0);
    let mut one = Budget::new(1);
    let large_head = weak_head_normalize(&mut arena, &signature, large_type, &mut one).unwrap();
    assert_eq!(one.remaining(), 0);
    assert_eq!(
        (small_type, large_type, small_head, large_head),
        (little_alias, large_alias, u1, u3)
    );
    let pi = arena.insert(Term::Pi {
        domain: little,
        codomain: large,
    });
    let reverse = arena.insert(Term::Pi {
        domain: large,
        codomain: little,
    });
    let mut both = Budget::new(2);
    let formation = infer_type(&mut arena, &caller, pi, &mut both).unwrap();
    assert_eq!(both.remaining(), 0);
    for term in [pi, reverse] {
        assert!(matches!(
            infer_type(&mut arena, &caller, term, &mut Budget::new(1)),
            Err(CoreError::StepCeiling)
        ));
        let ty = infer_type(&mut arena, &caller, term, &mut Budget::new(2)).unwrap();
        assert!(matches!(
            arena.get(ty),
            Term::Sort(Sort::Type(Level::Constant(3)))
        ));
    }

    // In (A : U4, z : A), the lambda body returns z. Its type mentions A,
    // which is two binders away once the lambda introduces its own parameter.
    let a = arena.insert(Term::Variable(0));
    let bad_pi = arena.insert(Term::Pi {
        domain: little,
        codomain: a,
    });
    let refusal = infer_type(&mut arena, &caller, bad_pi, &mut Budget::new(1)).unwrap_err();
    assert!(
        matches!(refusal, CoreError::NotASort { term, actual_type } if term == a && actual_type == little)
    );
    let body = arena.insert(Term::Variable(1));
    let lambda = arena.insert(Term::Lambda {
        domain: little,
        body,
    });
    let outer = caller.extend(u4).extend(a);
    let lambda_type = infer_type(&mut arena, &outer, lambda, &mut Budget::new(1)).unwrap();
    let Term::Pi { domain, codomain } = arena.get(lambda_type) else {
        panic!("expected a Pi");
    };
    assert_eq!(domain, little);
    assert!(matches!(arena.get(codomain), Term::Variable(2)));

    println!("physical case binders");
    let mut seen = Vec::new();
    let roots = [
        u4,
        a,
        little,
        large,
        small_type,
        large_type,
        small_head,
        large_head,
        pi,
        formation,
        body,
        lambda,
        lambda_type,
        codomain,
        bad_pi,
    ];
    for h in [u2, u3].into_iter().chain(roots) {
        emit(&arena, h, &mut seen);
    }
    emit_declarations(&rows);
    println!("physical roots {}", roots.map(key).join(" "));
}
