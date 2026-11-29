use super::{Built, Decision, lambdas, receive, term, type0};
use mathematical_kernel::scheme_dsl::{Syntax, apps, id, lam, pi, pis, scheme_at, v};
use mathematical_kernel::{
    Level, MathematicalCertificate, Term, TermArena, declare_inductive_family,
};

fn family(i: Syntax) -> Syntax {
    apps(scheme_at(0, vec![]), [i])
}

fn leaf(i: Syntax, value: Syntax) -> Syntax {
    apps(scheme_at(1, vec![]), [i, value])
}

fn fork(i: Syntax, j: Syntax, left: Syntax, right: Syntax) -> Syntax {
    apps(scheme_at(2, vec![]), [i, j, left, right])
}

fn evidence(index: Syntax, major: Syntax) -> Syntax {
    id(family(index), major.clone(), major)
}

fn reflexivity(index: Syntax, major: Syntax) -> Syntax {
    Syntax::Refl(Box::new(family(index)), Box::new(major))
}

fn motive_at(index: Syntax, major: Syntax) -> Syntax {
    pi("e", evidence(index, major), Syntax::Two)
}

fn field_types() -> [(&'static str, Syntax); 4] {
    [
        ("i", Syntax::Two),
        ("j", Syntax::Two),
        ("left", pi("z", Syntax::Two, family(v("i")))),
        ("right", pi("z", Syntax::Two, family(v("z")))),
    ]
}

// The two children have the same arity. The left child stays at the preceding
// field's index, while the right child takes its index from its own argument.
fn fold(select_right: bool) -> Syntax {
    let motive = lambdas(
        [("i", Syntax::Two), ("major", family(v("i")))],
        motive_at(v("i"), v("major")),
    );
    let leaf_case = lambdas(
        [
            ("i", Syntax::Two),
            ("value", Syntax::Two),
            ("e", evidence(v("i"), leaf(v("i"), v("value")))),
        ],
        v("value"),
    );
    let left_type = pi(
        "z",
        Syntax::Two,
        motive_at(v("i"), apps(v("left"), [v("z")])),
    );
    let right_type = pi(
        "z",
        Syntax::Two,
        motive_at(v("z"), apps(v("right"), [v("z")])),
    );
    let (ih, field, index) = if select_right {
        ("ih_right", "right", "j")
    } else {
        ("ih_left", "left", "i")
    };
    let selected = apps(
        v(ih),
        [v(index), reflexivity(v(index), apps(v(field), [v(index)]))],
    );
    let node = fork(v("i"), v("j"), v("left"), v("right"));
    let fork_case = lambdas(
        field_types(),
        lambdas(
            [
                ("ih_left", left_type),
                ("ih_right", right_type),
                ("e", evidence(v("j"), node)),
            ],
            selected,
        ),
    );
    let major = fork(
        v("x"),
        v("y"),
        lam("z", Syntax::Two, leaf(v("x"), v("x"))),
        lam("z", Syntax::Two, leaf(v("z"), v("y"))),
    );
    lambdas(
        [("x", Syntax::Two), ("y", Syntax::Two)],
        apps(
            scheme_at(3, vec![Level::Constant(0)]),
            [
                motive,
                leaf_case,
                fork_case,
                v("y"),
                major.clone(),
                reflexivity(v("y"), major),
            ],
        ),
    )
}

fn certificate(right: bool, expected_one: bool, caller: bool) -> Built {
    let mut arena = TermArena::new();
    if caller {
        arena.insert(Term::TwoOne);
    }
    let family_ty = term(&mut arena, pi("i", Syntax::Two, type0()));
    let leaf_ty = term(
        &mut arena,
        pis([("i", Syntax::Two), ("value", Syntax::Two)], family(v("i"))),
    );
    let fork_ty = term(&mut arena, pis(field_types(), family(v("j"))));
    let signature = declare_inductive_family(&mut arena, 0, 0, 0, family_ty, &[leaf_ty, fork_ty]);
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let head = term(&mut arena, fold(right));
    let outer = arena.insert(Term::Apply {
        function: head,
        argument: zero,
    });
    let value = arena.insert(Term::Apply {
        function: outer,
        argument: one,
    });
    let expected = if expected_one { one } else { zero };
    let goal = arena.insert(Term::Id {
        ty: two,
        left: value,
        right: expected,
    });
    let witness = if caller {
        goal
    } else {
        arena.insert(Term::Refl {
            ty: two,
            value: expected,
        })
    };
    (
        arena,
        MathematicalCertificate::with_signature(signature, vec![], witness, goal),
    )
}

pub(super) fn check() {
    for right in [false, true] {
        let submit = |expected| {
            receive(
                certificate(right, expected, true),
                certificate(right, expected, false),
            )
        };
        assert_eq!(submit(right), Decision::Accepted);
        assert_eq!(submit(!right), Decision::TypeMismatch);
        println!("recursive field {right} accepted; opposite child result TypeMismatch");
    }
}
