use super::{apply, arrow, constant, lambda};
use mathematical_kernel::{
    Budget, CoreError, Level, MathematicalCertificate, Sort, Term, TermArena,
    declare_inductive_family,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_wire::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

#[derive(Copy, Clone, Debug)]
enum Claim {
    Major,
    OtherMajor,
    ChildBit(bool),
    WrongChildIndex,
    WrongMajorIndex,
}

// A leaf keeps its bit index. A step always has index one, regardless of
// its child's index. Its branch must recurse at the child's original index.
fn certificate(claim: Claim) -> (TermArena, MathematicalCertificate) {
    let mut a = TermArena::new();
    let sort = a.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let bit = a.insert(Term::Two);
    let zero = a.insert(Term::TwoZero);
    let one = a.insert(Term::TwoOne);
    let v0 = a.insert(Term::Variable(0));
    let v1 = a.insert(Term::Variable(1));
    let v2 = a.insert(Term::Variable(2));
    let family = constant(&mut a, 0, vec![]);
    let family_ty = arrow(&mut a, &[bit], sort);
    let at_var = apply(&mut a, family, &[v0]);
    let at_outer = apply(&mut a, family, &[v1]);
    let at_one = apply(&mut a, family, &[one]);
    let leaf_ty = arrow(&mut a, &[bit], at_var);
    let step_ty = arrow(&mut a, &[bit, at_var], at_one);
    let signature = declare_inductive_family(&mut a, 0, 0, 0, family_ty, &[leaf_ty, step_ty]);
    let leaf = constant(&mut a, 1, vec![]);
    let step = constant(&mut a, 2, vec![]);
    let rec = constant(&mut a, 3, vec![Level::Constant(0)]);

    // P(i,t) pairs reflexivity on this exact t : Family i with the leaf's bit.
    let identity = a.insert(Term::Id {
        ty: at_outer,
        left: v0,
        right: v0,
    });
    let pair_ty = a.insert(Term::Sigma {
        domain: identity,
        codomain: bit,
    });
    let motive = lambda(&mut a, &[bit, at_var], pair_ty);
    let leaf_value = apply(&mut a, leaf, &[v0]);
    let refl_leaf = a.insert(Term::Refl {
        ty: at_var,
        value: leaf_value,
    });
    let leaf_pair = a.insert(Term::Pair {
        first: refl_leaf,
        second: v0,
    });
    let leaf_branch = lambda(&mut a, &[bit], leaf_pair);
    let step_value = apply(&mut a, step, &[v2, v1]);
    let refl_step = a.insert(Term::Refl {
        ty: at_one,
        value: step_value,
    });
    let child_bit = a.insert(Term::Snd { pair: v0 });
    let step_pair = a.insert(Term::Pair {
        first: refl_step,
        second: child_bit,
    });
    let step_branch = lambda(&mut a, &[bit, at_var, pair_ty], step_pair);

    let leaf_index = if matches!(claim, Claim::WrongChildIndex) {
        one
    } else {
        zero
    };
    let leaf_value = apply(&mut a, leaf, &[leaf_index]);
    let major = apply(&mut a, step, &[zero, leaf_value]);
    let major_index = if matches!(claim, Claim::WrongMajorIndex) {
        zero
    } else {
        one
    };
    let folded = apply(
        &mut a,
        rec,
        &[motive, leaf_branch, step_branch, major_index, major],
    );
    let (witness, goal) = if let Claim::ChildBit(value) = claim {
        let actual = a.insert(Term::Snd { pair: folded });
        let literal = if value { one } else { zero };
        (
            a.insert(Term::Refl {
                ty: bit,
                value: literal,
            }),
            a.insert(Term::Id {
                ty: bit,
                left: actual,
                right: literal,
            }),
        )
    } else {
        let endpoint = if matches!(claim, Claim::OtherMajor) {
            apply(&mut a, leaf, &[one])
        } else {
            major
        };
        (
            a.insert(Term::Fst { pair: folded }),
            a.insert(Term::Id {
                ty: at_one,
                left: endpoint,
                right: endpoint,
            }),
        )
    };
    (
        a,
        MathematicalCertificate::with_signature(signature, vec![], witness, goal),
    )
}

pub(super) fn check() {
    for claim in [
        Claim::Major,
        Claim::OtherMajor,
        Claim::ChildBit(false),
        Claim::ChildBit(true),
        Claim::WrongChildIndex,
        Claim::WrongMajorIndex,
    ] {
        let (submitted, proof) = certificate(claim);
        let (caller, mut request) = certificate(claim);
        request.term = request.expected;
        let key = mathematical_carrier_key(&caller, &request).unwrap();
        let payload = ProofTerm::Mathematical {
            type_identity: "IndexedFold".into(),
            certificate: encode_mathematical_certificate(&submitted, &proof).unwrap(),
        };
        let decision = verify_mathematical_proof_actual(
            &payload,
            "IndexedFold",
            &key,
            &BTreeSet::new(),
            &mut Budget::default(),
        );
        let expected = match claim {
            Claim::Major | Claim::ChildBit(false) => decision.is_ok(),
            Claim::WrongMajorIndex | Claim::WrongChildIndex => matches!(
                decision,
                Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
            ),
            Claim::ChildBit(true) | Claim::OtherMajor => {
                matches!(decision, Err(Error::Kernel(CoreError::TypeMismatch { .. })))
            }
        };
        assert!(expected, "indexed {claim:?}: {decision:?}");
        println!("Indexed {claim:?}: {decision:?}");
        if matches!(claim, Claim::Major) {
            let (other_arena, mut other) = certificate(Claim::OtherMajor);
            other.term = other.expected;
            let other_key = mathematical_carrier_key(&other_arena, &other).unwrap();
            assert_ne!(key, other_key);
            assert!(matches!(
                verify_mathematical_proof_actual(
                    &payload,
                    "IndexedFold",
                    &other_key,
                    &BTreeSet::new(),
                    &mut Budget::default()
                ),
                Err(Error::KernelCarrierMismatch)
            ));
            println!("Indexed Major with other major's request: KernelCarrierMismatch");
        }
    }
}
