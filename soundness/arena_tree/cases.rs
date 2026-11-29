use arena::Arena;
use mathematical_kernel::{
    Budget, Level, Signature, Sort, Term, TermArena, TermHandle, weak_head_normalize,
};

#[derive(Debug, PartialEq, Eq)]
enum Syntax {
    Variable(u32),
    Universe(Sort),
    Constant(u32, Vec<Level>),
    Pi(Box<Self>, Box<Self>),
    Id(Box<Self>, Box<Self>, Box<Self>),
}

fn read(lookup: &impl Fn(TermHandle) -> Option<Term>, handle: TermHandle) -> Option<Syntax> {
    let child = |h| read(lookup, h).map(Box::new);
    match lookup(handle)? {
        Term::Variable(i) => Some(Syntax::Variable(i)),
        Term::Sort(s) => Some(Syntax::Universe(s)),
        Term::Constant {
            declaration,
            levels,
        } => Some(Syntax::Constant(declaration, levels)),
        Term::Pi { domain, codomain } => Some(Syntax::Pi(child(domain)?, child(codomain)?)),
        Term::Id { ty, left, right } => Some(Syntax::Id(child(ty)?, child(left)?, child(right)?)),
        _ => None,
    }
}

// Use the same key type and Entry interface as certificate sharing.
fn check_sharing_keys(original: TermHandle, replacement: TermHandle) {
    let mut table = std::collections::HashMap::new();
    let mut intern = |term: Term| {
        let next = table.len();
        *table.entry(term).or_insert(next)
    };
    let pair = |child| Term::Pair {
        first: original,
        second: child,
    };
    assert_eq!(intern(pair(original)), 0);
    assert_eq!(intern(pair(original)), 0);
    assert_eq!(intern(pair(replacement)), 1);

    let constant = |right, second| Term::Constant {
        declaration: 3,
        levels: vec![
            Level::Maximum(
                Box::new(Level::Parameter(0)),
                Box::new(Level::Constant(right)),
            ),
            Level::Parameter(second),
        ],
    };
    assert_eq!(intern(constant(1, 2)), 2);
    assert_eq!(intern(constant(1, 2)), 2);
    assert_eq!(intern(constant(3, 2)), 3);
    assert_eq!(intern(constant(1, 3)), 4);
}

fn check_application_rebuild() {
    let mut arena = TermArena::new();
    let signature = Signature::new();
    let domain = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let bound = arena.insert(Term::Variable(0));
    let function = arena.insert(Term::Variable(1));
    let argument = arena.insert(Term::Variable(1));
    assert_ne!(function, argument);
    let identity = arena.insert(Term::Lambda {
        domain,
        body: bound,
    });
    let redex = arena.insert(Term::Apply {
        function: identity,
        argument: function,
    });
    let parent = arena.insert(Term::Apply {
        function: redex,
        argument,
    });

    let rebuilt =
        weak_head_normalize(&mut arena, &signature, parent, &mut Budget::default()).unwrap();
    assert_ne!(rebuilt, parent);
    assert_eq!(arena.get(rebuilt), Term::Apply { function, argument });
    assert_eq!(
        arena.get(parent),
        Term::Apply {
            function: redex,
            argument
        }
    );
    let size = arena.len();
    let reused = weak_head_normalize(&mut arena, &signature, rebuilt, &mut Budget::new(0)).unwrap();
    assert_eq!(reused, rebuilt);
    assert_eq!(arena.len(), size);
    println!("normalizing rebuilt the saved application and then reused its exact handle");
}

fn main() {
    check_application_rebuild();
    let mut kernel = TermArena::new();
    let local = kernel.insert(Term::Variable(0));
    let args = vec![
        Level::Maximum(Box::new(Level::Parameter(1)), Box::new(Level::Constant(9))),
        Level::Parameter(0),
    ];
    let global = kernel.insert(Term::Constant {
        declaration: 14,
        levels: args.clone(),
    });
    let pi = kernel.insert(Term::Pi {
        domain: global,
        codomain: local,
    });
    let before = read(&|h| Some(kernel.get(h)), pi).unwrap();
    let strict = kernel.insert(Term::Sort(Sort::Strict(Level::Parameter(3))));
    let shared = kernel.insert(Term::Id {
        ty: strict,
        left: pi,
        right: pi,
    });
    assert_eq!(
        before,
        Syntax::Pi(
            Box::new(Syntax::Constant(14, args)),
            Box::new(Syntax::Variable(0))
        )
    );
    assert_eq!(
        kernel.get(pi).bound_children().collect::<Vec<_>>(),
        vec![(global, 0), (local, 1)]
    );
    assert_eq!(read(&|h| Some(kernel.get(h)), pi), Some(before));
    let Syntax::Id(ty, left, right) = read(&|h| Some(kernel.get(h)), shared).unwrap() else {
        panic!("missing identity row")
    };
    assert_eq!(
        ty.as_ref(),
        &Syntax::Universe(Sort::Strict(Level::Parameter(3)))
    );
    assert_eq!(left, right);

    // Exercise reuse through the same generational arena used by TermArena.
    let mut raw = Arena::<Term>::new();
    let retired = raw.insert(Term::Variable(91));
    let live = raw.insert(Term::Variable(4));
    assert!(raw.free(retired));
    let parent = raw.insert(Term::Pi {
        domain: live,
        codomain: live,
    });
    assert_eq!(parent.arena_index(), retired.arena_index());
    assert_ne!(parent.generation(), retired.generation());
    assert!(parent.arena_index() < live.arena_index());
    assert!(raw.try_get(retired).is_none());
    assert_eq!(
        read(&|h| raw.try_get(h).cloned(), parent),
        Some(Syntax::Pi(
            Box::new(Syntax::Variable(4)),
            Box::new(Syntax::Variable(4))
        ))
    );
    // Freeing a referenced row invalidates its parent's interpretation; reuse cannot repair that reference.
    assert!(raw.free(live));
    let replacement = raw.insert(Term::Variable(77));
    assert_eq!(replacement.arena_index(), live.arena_index());
    assert_ne!(replacement.generation(), live.generation());
    check_sharing_keys(live, replacement);
    assert!(raw.try_get(parent).is_some());
    assert!(read(&|h| raw.try_get(h).cloned(), parent).is_none());
    assert!(raw.try_get(TermHandle::invalid()).is_none());
    let dummy = raw.insert(Term::Dummy);
    assert!(raw.try_get(dummy).is_some());
    assert!(read(&|h| raw.try_get(h).cloned(), dummy).is_none());
    println!(
        "append preserved ordered shared syntax; reused parent slot retained the live child; stale generation and Dummy have no tree"
    );
}
