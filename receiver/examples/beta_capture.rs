use mathematical_kernel::{
    Budget, CoreError, MathematicalCertificate, Term, TermArena, verify_mathematical_certificate,
};

fn main() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let inner = arena.insert(Term::Variable(0));
    let outer = arena.insert(Term::Variable(1));
    let keep_outer = arena.insert(Term::Lambda {
        domain: two,
        body: outer,
    });
    let keep_inner = arena.insert(Term::Lambda {
        domain: two,
        body: inner,
    });
    let constant_function = arena.insert(Term::Lambda {
        domain: two,
        body: keep_outer,
    });
    // Under z : Two, (λ x. λ y. x) z reduces to λ y. z.
    let redex = arena.insert(Term::Apply {
        function: constant_function,
        argument: inner,
    });
    let arrow = arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    let term = arena.insert(Term::Refl {
        ty: arrow,
        value: redex,
    });
    for (expected_body, valid) in [(keep_outer, true), (keep_inner, false)] {
        let expected = arena.insert(Term::Id {
            ty: arrow,
            left: redex,
            right: expected_body,
        });
        let cert = MathematicalCertificate::with_signature(vec![], vec![two], term, expected);
        let verdict = verify_mathematical_certificate(&mut arena, &cert, &mut Budget::default());
        if valid {
            verdict.expect("substitution must preserve the free variable");
        } else {
            assert!(
                matches!(verdict, Err(CoreError::TypeMismatch { .. })),
                "{verdict:?}"
            );
        }
    }
    println!("Accepted the free variable under a binder and rejected capture at the same type.");
}
