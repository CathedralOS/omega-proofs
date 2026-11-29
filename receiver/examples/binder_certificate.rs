use mathematical_kernel::{
    Budget, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError, encode_mathematical_certificate, mathematical_carrier_key,
    verify_mathematical_proof_actual,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Goal {
    Original,
    Changed,
}

#[derive(Clone, Copy, Debug)]
enum Family {
    PolyIdentity,
    DependentPair,
    BetaEndpoint,
}

impl Family {
    fn name(self) -> &'static str {
        match self {
            Self::PolyIdentity => "poly_identity",
            Self::DependentPair => "dependent_pair",
            Self::BetaEndpoint => "bool_endpoint",
        }
    }
}

fn endpoint_types(arena: &mut TermArena, two: TermHandle, goal: Goal) -> (TermHandle, TermHandle) {
    let zero = arena.insert(Term::TwoZero);
    let bound = arena.insert(Term::Variable(0));
    let identity = arena.insert(Term::Lambda {
        domain: two,
        body: bound,
    });
    let applied = arena.insert(Term::Apply {
        function: identity,
        argument: bound,
    });
    let original_identity = arena.insert(Term::Id {
        ty: two,
        left: bound,
        right: applied,
    });
    let original = arena.insert(Term::Pi {
        domain: two,
        codomain: original_identity,
    });
    let requested_identity = arena.insert(Term::Id {
        ty: two,
        left: bound,
        right: if goal == Goal::Original { bound } else { zero },
    });
    let expected = arena.insert(Term::Pi {
        domain: two,
        codomain: requested_identity,
    });
    (original, expected)
}

fn polymorphic_types(
    arena: &mut TermArena,
    two: TermHandle,
    goal: Goal,
    family: Family,
) -> (TermHandle, TermHandle) {
    let level = Level::Constant(0);
    let redundant = Level::Maximum(Box::new(level.clone()), Box::new(level.clone()));
    let original_domain = arena.insert(Term::Sort(Sort::Type(redundant)));
    let requested_domain = arena.insert(Term::Sort(Sort::Type(level)));
    let var = arena.insert(Term::Variable(0));
    if matches!(family, Family::DependentPair) {
        let original = arena.insert(Term::Sigma {
            domain: original_domain,
            codomain: var,
        });
        let expected = arena.insert(Term::Sigma {
            domain: requested_domain,
            codomain: if goal == Goal::Original { var } else { two },
        });
        return (original, expected);
    }
    let outer = arena.insert(Term::Variable(1));
    let original_body = arena.insert(Term::Pi {
        domain: var,
        codomain: outer,
    });
    let expected_body = arena.insert(Term::Pi {
        domain: var,
        codomain: if goal == Goal::Original { outer } else { two },
    });
    let original = arena.insert(Term::Pi {
        domain: original_domain,
        codomain: original_body,
    });
    let expected = arena.insert(Term::Pi {
        domain: requested_domain,
        codomain: expected_body,
    });
    (original, expected)
}

// The first opaque declaration supplies the witness. The second gives the
// caller an unrelated grant with which to test authorization.
fn certificate(arena: &mut TermArena, goal: Goal, family: Family) -> MathematicalCertificate {
    let two = arena.insert(Term::Two);
    let (original, expected) = match family {
        Family::BetaEndpoint => endpoint_types(arena, two, goal),
        Family::PolyIdentity | Family::DependentPair => polymorphic_types(arena, two, goal, family),
    };
    let type_key = |ty| {
        mathematical_carrier_key(
            arena,
            &MathematicalCertificate::with_signature(vec![], vec![], ty, ty),
        )
        .unwrap()
    };
    assert_ne!(type_key(original), type_key(expected));
    let witness = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![],
    });
    MathematicalCertificate::with_signature(
        vec![
            Declaration::assumption(0, original),
            Declaration::assumption(0, two),
        ],
        vec![],
        witness,
        expected,
    )
}

fn check_family(family: Family) {
    let goals = [Goal::Original, Goal::Changed];
    let (mut accepted, mut missing, mut mismatches, mut retargeted) = (0, 0, 0, 0);
    for claim in goals {
        let mut sender = TermArena::new();
        let received = certificate(&mut sender, claim, family);
        let actual = ProofTerm::Mathematical {
            type_identity: family.name().into(),
            certificate: encode_mathematical_certificate(&sender, &received).unwrap(),
        };
        for requested in goals {
            let mut caller = TermArena::new();
            caller.insert(Term::Empty);
            let request = certificate(&mut caller, requested, family);
            let key = mathematical_carrier_key(&caller, &request).unwrap();
            for grants in [
                BTreeSet::new(),
                BTreeSet::from([1]),
                BTreeSet::from([0]),
                BTreeSet::from([0, 1]),
            ] {
                let r = verify_mathematical_proof_actual(
                    &actual,
                    family.name(),
                    &key,
                    &grants,
                    &mut Budget::default(),
                );
                let correct = if claim != requested {
                    retargeted += 1;
                    matches!(r, Err(MathematicalProofActualError::KernelCarrierMismatch))
                } else if claim == Goal::Changed {
                    mismatches += 1;
                    matches!(
                        r,
                        Err(MathematicalProofActualError::Kernel(
                            CoreError::TypeMismatch { .. }
                        ))
                    )
                } else if grants.contains(&0) {
                    accepted += 1;
                    r.is_ok()
                } else {
                    missing += 1;
                    matches!(&r,Err(MathematicalProofActualError::UngrantedAssumptions(missing)) if *missing == BTreeSet::from([0]))
                };
                assert!(
                    correct,
                    "unexpected receiver result with grants {grants:?}: {r:?}"
                );
            }
        }
    }
    let count = accepted + missing + mismatches + retargeted;
    println!(
        "{family:?} {count} dependent certificates: {accepted} accepted, {missing} missing witness grants, {mismatches} type mismatches, {retargeted} retargeted"
    );
}

fn main() {
    for f in [
        Family::PolyIdentity,
        Family::DependentPair,
        Family::BetaEndpoint,
    ] {
        check_family(f);
    }
}
