use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, Sort, Term, TermArena, TermHandle,
    check_signature, infer_type,
};

fn maximum(left: Level, right: Level) -> Level {
    Level::Maximum(Box::new(left), Box::new(right))
}

fn successor(level: Level) -> Level {
    Level::Successor(Box::new(level))
}

// The proof harness reads these finite trees from the actual argument and returned
// handles. The prefix format keeps operands in arena order and preserves every level.
fn level_tokens(level: &Level) -> String {
    match level {
        Level::Constant(n) => format!("lit {n}"),
        Level::Parameter(i) => format!("param {i}"),
        Level::Successor(x) => format!("next {}", level_tokens(x)),
        Level::Maximum(x, y) => format!("join {} {}", level_tokens(x), level_tokens(y)),
    }
}

fn observe(arena: &TermArena, handle: TermHandle) -> String {
    match arena.get(handle) {
        Term::Constant {
            declaration,
            levels,
        } => {
            let args: Vec<_> = levels.iter().map(level_tokens).collect();
            format!("global {declaration} {} {}", args.len(), args.join(" "))
        }
        Term::Sort(Sort::Strict(l)) => format!("strict {}", level_tokens(&l)),
        Term::Sort(Sort::Type(l)) => format!("relevant {}", level_tokens(&l)),
        Term::Pi { domain, codomain } => {
            format!("pi {} {}", observe(arena, domain), observe(arena, codomain))
        }
        Term::Sigma { domain, codomain } => {
            format!(
                "sigma {} {}",
                observe(arena, domain),
                observe(arena, codomain)
            )
        }
        _ => panic!("unexpected constructor in the polymorphic lookup fixture"),
    }
}

fn main() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let base = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let reference = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![successor(Level::Parameter(1)), Level::Parameter(0)],
    });
    let sort = arena.insert(Term::Sort(Sort::Strict(maximum(
        Level::Parameter(0),
        successor(Level::Parameter(1)),
    ))));
    let pair = arena.insert(Term::Sigma {
        domain: reference,
        codomain: sort,
    });
    let product = arena.insert(Term::Pi {
        domain: reference,
        codomain: pair,
    });
    let decls = [
        Declaration::assumption(2, base),
        Declaration::assumption(2, product),
    ];
    let sig = check_signature(&mut arena, &decls, &mut budget).unwrap();
    let ctx = Context::with_level_arity(1).with_signature(sig);
    let first = Level::Constant(4);
    let second = Level::Parameter(0);
    let name = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![first.clone(), second.clone()],
    });
    println!("constant-query {}", observe(&arena, name));
    println!("declared-type {}", observe(&arena, decls[1].ty));
    let result = infer_type(&mut arena, &ctx, name, &mut budget).unwrap();
    println!("inferred-type {}", observe(&arena, result));
    let Term::Pi { domain, codomain } = arena.get(result) else {
        panic!("expected the declared product")
    };
    assert_eq!(
        arena.get(domain),
        Term::Constant {
            declaration: 0,
            levels: vec![successor(second.clone()), first.clone()]
        }
    );
    let Term::Sigma {
        domain: shared,
        codomain: end,
    } = arena.get(codomain)
    else {
        panic!("expected the declared pair type")
    };
    assert_eq!(domain, shared);
    assert_eq!(
        arena.get(end),
        Term::Sort(Sort::Strict(maximum(first, successor(second))))
    );

    let arity = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![Level::Constant(0)],
    });
    assert!(matches!(
        infer_type(&mut arena, &ctx, arity, &mut budget),
        Err(CoreError::DeclarationArityMismatch {
            declaration: 1,
            expected: 2,
            supplied: 1
        })
    ));
    let scope = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![Level::Constant(4), successor(Level::Parameter(1))],
    });
    assert!(matches!(
        infer_type(&mut arena, &ctx, scope, &mut budget),
        Err(CoreError::UnboundLevelParameter { index: 1, arity: 1 })
    ));
}
