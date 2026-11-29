use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, Sort, Term, TermArena, check_signature,
    infer_type,
};

fn main() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let two = arena.insert(Term::Two);
    let inner = arena.insert(Term::Variable(1));
    let stored = arena.insert(Term::Pi {
        domain: universe,
        codomain: inner,
    });
    let context = Context::empty().extend(universe).extend(stored).extend(two);
    let result = infer_type(&mut arena, &context, inner, &mut budget).unwrap();
    let Term::Pi { domain, codomain } = arena.get(result) else {
        panic!("expected the stored dependent function type")
    };
    assert_eq!(domain, universe);
    assert_eq!(arena.get(codomain), Term::Variable(3));
    let missing = arena.insert(Term::Variable(3));
    assert!(matches!(
        infer_type(&mut arena, &context, missing, &mut budget),
        Err(CoreError::UnboundVariable {
            index: 3,
            context_depth: 3
        })
    ));

    for sort in [
        Sort::Type(Level::Constant(4)),
        Sort::Strict(Level::Constant(4)),
    ] {
        let term = arena.insert(Term::Sort(sort));
        let ty = infer_type(&mut arena, &Context::empty(), term, &mut budget).unwrap();
        assert_eq!(arena.get(ty), Term::Sort(Sort::Type(Level::Constant(5))));
    }
    let maximum = arena.insert(Term::Sort(Sort::Type(Level::Constant(u32::MAX))));
    assert!(matches!(
        infer_type(&mut arena, &Context::empty(), maximum, &mut budget),
        Err(CoreError::LevelOverflow)
    ));

    let bound = arena.insert(Term::Variable(0));
    let dependent = arena.insert(Term::Pi {
        domain: universe,
        codomain: bound,
    });
    let declarations = [
        Declaration::assumption(0, two),
        Declaration::assumption(0, dependent),
    ];
    let signature = check_signature(&mut arena, &declarations, &mut budget).unwrap();
    let global_context = Context::empty().with_signature(signature);
    let name = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![],
    });
    let ty = infer_type(&mut arena, &global_context, name, &mut budget).unwrap();
    assert_eq!(ty, dependent);
    let wrong_arity = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![Level::Constant(0)],
    });
    assert!(matches!(
        infer_type(&mut arena, &global_context, wrong_arity, &mut budget),
        Err(CoreError::DeclarationArityMismatch {
            declaration: 1,
            expected: 0,
            supplied: 1
        })
    ));
    println!(
        "Checked dependent variable lookup, both literal universe sorts, and the exact monomorphic declaration handle."
    );
}
