use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    check_signature, convertible, verify_mathematical_certificate,
};

pub fn run() {
    let mut arena = TermArena::new();
    let small = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let large = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let top = arena.insert(Term::Sort(Sort::Type(Level::Constant(2))));
    let inner = arena.insert(Term::Variable(0));
    let outer = arena.insert(Term::Variable(1));
    let id = arena.insert(Term::Lambda {
        domain: small,
        body: inner,
    });
    let redex = arena.insert(Term::Apply {
        function: id,
        argument: outer,
    });

    // Under P and Q the expected result is P. The accepted goal computes P under
    // both binders, while the other codomain picks Q. All four goals form.
    let mut nested = |domain, codomain| {
        let inner_pi = arena.insert(Term::Pi { domain, codomain });
        let outer_pi = arena.insert(Term::Pi {
            domain: small,
            codomain: inner_pi,
        });
        (inner_pi, outer_pi)
    };
    let (left_inner, left) = nested(small, outer);
    let (beta_inner, beta) = nested(small, redex);
    let (_, other_binder) = nested(small, inner);
    let (_, other_domain) = nested(inner, outer);
    let name = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![],
    });
    let decls = vec![Declaration::assumption(0, left)];
    let signature = check_signature(&mut arena, &decls, &mut Budget::default()).unwrap();
    let ctx = Context::empty().with_signature(signature);
    for (goal, expected) in [(beta, true), (other_binder, false), (other_domain, false)] {
        assert!(!arena.structurally_equal(left, goal));
        assert_eq!(
            convertible(&mut arena, &ctx, left, goal, large, &mut Budget::default()),
            Ok(expected)
        );
        let certificate =
            MathematicalCertificate::with_signature(decls.clone(), vec![], name, goal);
        let verified =
            verify_mathematical_certificate(&mut arena, &certificate, &mut Budget::default());
        if expected {
            verified.unwrap();
        } else {
            assert!(
                matches!(verified, Err(CoreError::TypeMismatch { .. })),
                "{verified:?}"
            );
        }
    }
    let roots = [
        small,
        large,
        top,
        inner,
        outer,
        id,
        redex,
        left_inner,
        beta_inner,
        left,
        beta,
        other_binder,
        other_domain,
    ];
    println!("physical case picompare");
    let mut seen = Vec::new();
    for h in roots {
        super::emit(&arena, h, &mut seen);
    }
    println!("physical roots {}", roots.map(super::key).join(" "));
    println!(
        "nested Pi comparison: conversion and certificate accepted the beta codomain; refused the other binder and domain"
    );
}
