use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, Signature, Sort, Term, TermArena, infer_type,
    instantiate_levels,
};

fn main() {
    let mut arena = TermArena::new();
    let left = Level::Parameter(0);
    let right = Level::Parameter(1);
    let closed = arena.insert(Term::Variable(0));
    let strict = arena.insert(Term::Sort(Sort::Strict(left.clone())));
    let relevant = arena.insert(Term::Sort(Sort::Type(right.clone())));
    let global = arena.insert(Term::Constant {
        declaration: 17,
        levels: vec![right, Level::Successor(Box::new(left)), Level::Constant(8)],
    });
    let id = arena.insert(Term::Id {
        ty: relevant,
        left: strict,
        right: global,
    });
    let pi = arena.insert(Term::Pi {
        domain: id,
        codomain: closed,
    });
    let root = arena.insert(Term::Apply {
        function: pi,
        argument: id,
    });
    let sig = Signature::from_declarations(vec![Declaration::assumption(2, root)]);
    let ctx = Context::with_level_arity(1).with_signature(sig);
    let args = vec![Level::Parameter(0), Level::Constant(3)];
    let constant = arena.insert(Term::Constant {
        declaration: 0,
        levels: args.clone(),
    });
    let ty = infer_type(&mut arena, &ctx, constant, &mut Budget::default()).unwrap();
    let Term::Apply { function, argument } = arena.get(ty) else {
        panic!("expected application")
    };
    assert_eq!(
        arena.get(function),
        Term::Pi {
            domain: argument,
            codomain: closed
        }
    );
    let Term::Id { ty, left, right } = arena.get(argument) else {
        panic!("expected identity type")
    };
    assert_eq!(arena.get(ty), Term::Sort(Sort::Type(Level::Constant(3))));
    assert_eq!(
        arena.get(left),
        Term::Sort(Sort::Strict(Level::Parameter(0)))
    );
    assert_eq!(
        arena.get(right),
        Term::Constant {
            declaration: 17,
            levels: vec![
                Level::Constant(3),
                Level::Successor(Box::new(Level::Parameter(0))),
                Level::Constant(8)
            ]
        }
    );
    assert_eq!(instantiate_levels(&mut arena, closed, &[]), Ok(closed));

    // A malformed signature can be built through the public unchecked constructor.
    // The global lookup must still refuse the missing formal in its declared type.
    let malformed = arena.insert(Term::Constant {
        declaration: 19,
        levels: vec![Level::Constant(0), Level::Parameter(u32::MAX)],
    });
    let malformed = arena.insert(Term::Pi {
        domain: closed,
        codomain: malformed,
    });
    let sig = Signature::from_declarations(vec![Declaration::assumption(2, malformed)]);
    let ctx = Context::with_level_arity(1).with_signature(sig);
    assert_eq!(
        infer_type(&mut arena, &ctx, constant, &mut Budget::default()),
        Err(CoreError::UnboundLevelParameter {
            index: u32::MAX,
            arity: 2
        })
    );
    let open_actual = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![Level::Parameter(1), Level::Constant(7)],
    });
    assert_eq!(
        infer_type(&mut arena, &ctx, open_actual, &mut Budget::default()),
        Err(CoreError::UnboundLevelParameter { index: 1, arity: 1 })
    );
    println!(
        "global typing preserved the declaration, ordered levels, both sorts, shared child and bound variable; missing formal and actual rejected"
    );
}
