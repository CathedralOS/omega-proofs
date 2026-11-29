use mathematical_kernel::scheme_dsl::{Syntax, apps, build, id, lam, pi, pis, scheme_at, sort, v};
use mathematical_kernel::{
    Budget, CoreError, Declaration, Level, MathematicalCertificate, Term, TermArena, TermHandle,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_wire::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};
mod ordered;

#[derive(Copy, Clone, PartialEq, Debug)]
enum Change {
    None,
    FieldEvidence,
    RecursiveDomain,
    HypothesisIndex,
    OutputIndex,
    OtherChild,
}

fn type0() -> Syntax {
    sort(Level::Constant(0))
}
fn family_at(a: Syntax, i: Syntax) -> Syntax {
    apps(scheme_at(0, vec![]), [a, i])
}
fn recursor() -> Syntax {
    scheme_at(3, vec![Level::Constant(0)])
}
fn leaf(a: Syntax, x: Syntax) -> Syntax {
    apps(scheme_at(1, vec![]), [a, x])
}
fn step(a: Syntax, arguments: impl IntoIterator<Item = Syntax>) -> Syntax {
    apps(scheme_at(2, vec![]), std::iter::once(a).chain(arguments))
}
fn term(a: &mut TermArena, s: Syntax) -> TermHandle {
    build(a, &mut vec![], &s)
}
fn index_ty(a: Syntax) -> Syntax {
    pi("t", a.clone(), a)
}
fn constant_index(a: Syntax, name: &'static str) -> Syntax {
    lam("t", a, v(name))
}
fn equality(a: Syntax, right: &'static str) -> Syntax {
    id(a, v("x"), v(right))
}
fn family_signature(arena: &mut TermArena, caller: bool) -> Vec<Declaration> {
    let a = v("A");
    let family = term(
        arena,
        pi("A", type0(), pi("i", index_ty(a.clone()), type0())),
    );
    let leaf = term(
        arena,
        pis(
            [("A", type0()), ("x", a.clone())],
            family_at(a.clone(), constant_index(a.clone(), "x")),
        ),
    );
    let evidence = equality(a.clone(), "y");
    let child = pi(
        "z",
        evidence.clone(),
        family_at(a.clone(), constant_index(a.clone(), "x")),
    );
    let step = term(
        arena,
        pis(
            [
                ("A", type0()),
                ("x", a.clone()),
                ("y", a.clone()),
                ("p", evidence),
                ("f", child),
            ],
            family_at(a.clone(), constant_index(a, "y")),
        ),
    );
    if caller {
        let expected = term(arena, expected_type(Change::None, Level::Parameter(0)));
        vec![
            Declaration::inductive(0, 1, 2, family),
            Declaration::constructor(0, 0, 0, leaf),
            Declaration::constructor(0, 0, 1, step),
            Declaration::recursor(1, 0, expected),
        ]
    } else {
        mathematical_kernel::declare_inductive_family(arena, 0, 0, 1, family, &[leaf, step])
    }
}

// Handwrite the target using binder names. No variable indices or generated type enter this construction.
fn expected_type(change: Change, elimination: Level) -> Syntax {
    let a = v("A");
    let i = index_ty(a.clone());
    let motive = pis(
        [("i", i.clone()), ("value", family_at(a.clone(), v("i")))],
        sort(elimination),
    );
    let leaf_branch = pi(
        "x",
        a.clone(),
        apps(
            v("P"),
            [constant_index(a.clone(), "x"), leaf(a.clone(), v("x"))],
        ),
    );
    let evidence = equality(
        a.clone(),
        if change == Change::FieldEvidence {
            "x"
        } else {
            "y"
        },
    );
    let child_domain = equality(
        a.clone(),
        if change == Change::RecursiveDomain {
            "x"
        } else {
            "y"
        },
    );
    let child = pi(
        "z",
        child_domain.clone(),
        family_at(a.clone(), constant_index(a.clone(), "x")),
    );
    let ih_index = constant_index(
        a.clone(),
        if change == Change::HypothesisIndex {
            "y"
        } else {
            "x"
        },
    );
    let ih = pi(
        "z",
        child_domain,
        apps(
            v("P"),
            [
                ih_index,
                if change == Change::OtherChild {
                    leaf(a.clone(), v("x"))
                } else {
                    apps(v("f"), [v("z")])
                },
            ],
        ),
    );
    let out = constant_index(
        a.clone(),
        if change == Change::OutputIndex {
            "x"
        } else {
            "y"
        },
    );
    let step_branch = pis(
        [
            ("x", a.clone()),
            ("y", a.clone()),
            ("p", evidence),
            ("f", child),
            ("ih", ih),
        ],
        apps(
            v("P"),
            [out, step(a.clone(), [v("x"), v("y"), v("p"), v("f")])],
        ),
    );
    pis(
        [
            ("A", type0()),
            ("P", motive),
            ("leaf_branch", leaf_branch),
            ("step_branch", step_branch),
            ("i", i),
            ("major", family_at(a, v("i"))),
        ],
        apps(v("P"), [v("i"), v("major")]),
    )
}

fn type_certificate(change: Change, caller: bool) -> (TermArena, MathematicalCertificate) {
    let mut a = TermArena::new();
    if caller {
        a.insert(Term::Two);
    }
    let sig = family_signature(&mut a, caller);
    let ty = term(&mut a, expected_type(change, Level::Constant(0)));
    let actual =
        mathematical_kernel::instantiate_levels(&mut a, sig[3].ty, &[Level::Constant(0)]).unwrap();
    assert_eq!(
        a.structurally_equal(actual, ty),
        change == Change::None,
        "the authored type must differ in every negative case"
    );
    let rec = term(&mut a, recursor());
    let goal = a.insert(Term::Id {
        ty,
        left: rec,
        right: rec,
    });
    let proof = if caller {
        goal
    } else {
        a.insert(Term::Refl { ty, value: rec })
    };
    (
        a,
        MathematicalCertificate::with_signature(sig, vec![], proof, goal),
    )
}
fn lambdas<const N: usize>(xs: [(&'static str, Syntax); N], body: Syntax) -> Syntax {
    xs.into_iter()
        .rev()
        .fold(body, |result, (name, domain)| lam(name, domain, result))
}
// Fold Step by calling the induction hypothesis on the constructor's equality evidence.
fn fold() -> Syntax {
    let a = Syntax::Two;
    let evidence = equality(a.clone(), "y");
    let motive = lambdas(
        [
            ("i", index_ty(a.clone())),
            ("t", family_at(a.clone(), v("i"))),
        ],
        a.clone(),
    );
    let leaf_branch = lam("x", a.clone(), v("x"));
    let child = pi(
        "z",
        evidence.clone(),
        family_at(a.clone(), constant_index(a.clone(), "x")),
    );
    let hypothesis = pi("z", evidence.clone(), a.clone());
    let branch = lambdas(
        [
            ("x", a.clone()),
            ("y", a.clone()),
            ("p", evidence),
            ("f", child),
            ("ih", hypothesis),
        ],
        apps(v("ih"), [v("p")]),
    );
    let proof = Syntax::Refl(Box::new(a.clone()), Box::new(v("b")));
    let child = lam("z", id(a.clone(), v("b"), v("b")), leaf(a.clone(), v("b")));
    let major = step(a.clone(), [v("b"), v("b"), proof, child]);
    lam(
        "b",
        a.clone(),
        apps(
            recursor(),
            [
                a.clone(),
                motive,
                leaf_branch,
                branch,
                constant_index(a, "b"),
                major,
            ],
        ),
    )
}
fn computation(input: bool, demand: bool, caller: bool) -> (TermArena, MathematicalCertificate) {
    let mut a = TermArena::new();
    if caller {
        a.insert(Term::TwoOne);
    }
    let sig = family_signature(&mut a, caller);
    let head = term(&mut a, fold());
    let ty = a.insert(Term::Two);
    let val = a.insert(if input { Term::TwoOne } else { Term::TwoZero });
    let literal = a.insert(if demand { Term::TwoOne } else { Term::TwoZero });
    let lhs = a.insert(Term::Apply {
        function: head,
        argument: val,
    });
    let goal = a.insert(Term::Id {
        ty,
        left: lhs,
        right: literal,
    });
    let proof = if caller {
        goal
    } else {
        a.insert(Term::Refl { ty, value: literal })
    };
    (
        a,
        MathematicalCertificate::with_signature(sig, vec![], proof, goal),
    )
}
type Built = (TermArena, MathematicalCertificate);
#[derive(Debug, PartialEq, Eq)]
enum Decision {
    Accepted,
    ArgumentTypeMismatch,
    TypeMismatch,
    InvalidRecursorType,
    KernelCarrierMismatch,
}
fn receive(request: Built, submission: Built) -> Decision {
    let (a, proof) = submission;
    let (other, request) = request;
    let key = mathematical_carrier_key(&other, &request).unwrap();
    let supplied = ProofTerm::Mathematical {
        type_identity: "DependentFormation".into(),
        certificate: encode_mathematical_certificate(&a, &proof).unwrap(),
    };
    match verify_mathematical_proof_actual(
        &supplied,
        "DependentFormation",
        &key,
        &BTreeSet::new(),
        &mut Budget::default(),
    ) {
        Ok(()) => Decision::Accepted,
        Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. })) => {
            Decision::ArgumentTypeMismatch
        }
        Err(Error::Kernel(CoreError::TypeMismatch { .. })) => Decision::TypeMismatch,
        Err(Error::Kernel(CoreError::InvalidRecursorType)) => Decision::InvalidRecursorType,
        Err(Error::KernelCarrierMismatch) => Decision::KernelCarrierMismatch,
        other => panic!("unexpected receiver result: {other:?}"),
    }
}
fn main() {
    ordered::check();
    for change in [
        Change::None,
        Change::FieldEvidence,
        Change::RecursiveDomain,
        Change::HypothesisIndex,
        Change::OutputIndex,
    ] {
        let decision = receive(
            type_certificate(change, true),
            type_certificate(change, false),
        );
        let category = match (&change, &decision) {
            (Change::None, Decision::Accepted) => "accepted",
            (_, Decision::ArgumentTypeMismatch) if change != Change::None => "ArgumentTypeMismatch",
            _ => panic!("unexpected {change:?} decision: {decision:?}"),
        };
        println!("recursor type {change:?} {category}");
    }
    let changed = receive(
        type_certificate(Change::OtherChild, true),
        type_certificate(Change::OtherChild, false),
    );
    assert!(
        changed == Decision::TypeMismatch,
        "wrong induction hypothesis: {changed:?}"
    );
    println!("different recursive child TypeMismatch");
    let forged = |caller| {
        let (mut a, mut cert) = type_certificate(Change::OtherChild, caller);
        let checked =
            mathematical_kernel::check_signature(&mut a, &cert.signature, &mut Budget::default())
                .unwrap();
        let ctx = mathematical_kernel::Context::with_level_arity(1).with_signature(checked);
        cert.signature[3].ty = term(
            &mut a,
            expected_type(Change::OtherChild, Level::Parameter(0)),
        );
        mathematical_kernel::infer_sort(&mut a, &ctx, cert.signature[3].ty, &mut Budget::default())
            .expect("the altered recursor declaration is a well-formed type");
        (a, cert)
    };
    let bad = receive(forged(true), forged(false));
    assert!(
        bad == Decision::InvalidRecursorType,
        "wrong registered rule: {bad:?}"
    );
    println!("well-formed forged declaration InvalidRecursorType");
    for b in [false, true] {
        let yes = receive(computation(b, b, true), computation(b, b, false));
        assert!(yes == Decision::Accepted, "fold {b}: {yes:?}");
        let wrong = receive(computation(b, !b, true), computation(b, !b, false));
        assert!(
            wrong == Decision::TypeMismatch,
            "opposite fold {b}: {wrong:?}"
        );
        let other = receive(computation(b, !b, true), computation(b, b, false));
        assert!(
            other == Decision::KernelCarrierMismatch,
            "changed demand {b}: {other:?}"
        );
        println!(
            "fold {b} accepted; opposite value TypeMismatch; changed demand KernelCarrierMismatch"
        );
    }
}
