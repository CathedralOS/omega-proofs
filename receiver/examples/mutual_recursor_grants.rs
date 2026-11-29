use mathematical_kernel::{
    Budget, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena, TermHandle,
    check_signature, declare_mutual_inductive_family, instantiate_levels,
    judgment_assumption_closure, weak_head_normalize,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError, encode_mathematical_certificate, mathematical_carrier_key,
    verify_mathematical_proof_actual,
};

fn constant(arena: &mut TermArena, declaration: u32, levels: Vec<Level>) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels,
    })
}

fn apply(arena: &mut TermArena, mut function: TermHandle, arguments: &[TermHandle]) -> TermHandle {
    for &argument in arguments {
        function = arena.insert(Term::Apply { function, argument });
    }
    function
}

fn main() {
    let mut arena = TermArena::new();
    let sort = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let x = constant(&mut arena, 0, vec![]);
    // Only B is indexed. Its index type is a definition that unfolds to X.
    let mut declarations = vec![
        Declaration::assumption(0, sort),
        Declaration::assumption(0, sort),
        Declaration::definition(0, sort, x),
    ];
    let index_ty = constant(&mut arena, 2, vec![]);
    let a = constant(&mut arena, 3, vec![]);
    let b = constant(&mut arena, 4, vec![]);
    let zero = arena.insert(Term::Variable(0));
    let one = arena.insert(Term::Variable(1));
    let indexed = arena.insert(Term::Pi {
        domain: index_ty,
        codomain: sort,
    });
    let result = apply(&mut arena, b, &[one]);
    let field = arena.insert(Term::Pi {
        domain: a,
        codomain: result,
    });
    let from_a = arena.insert(Term::Pi {
        domain: index_ty,
        codomain: field,
    });
    declarations.extend(declare_mutual_inductive_family(
        &mut arena,
        3,
        0,
        0,
        &[sort, indexed],
        &[(0, a), (1, from_a)],
    ));
    let signature = check_signature(&mut arena, &declarations, &mut Budget::default()).unwrap();
    let grants = BTreeSet::from([0]);
    for ordinal in [7, 8] {
        let recursor = constant(&mut arena, ordinal, vec![Level::Constant(0)]);
        assert_eq!(
            judgment_assumption_closure(&arena, &signature, &[recursor]),
            grants
        );
        let cert = MathematicalCertificate {
            signature: declarations.clone(),
            level_arity: 0,
            context: Vec::new(),
            term: recursor,
            expected: instantiate_levels(
                &mut arena,
                declarations[ordinal as usize].ty,
                &[Level::Constant(0)],
            )
            .unwrap(),
        };
        let actual = ProofTerm::Mathematical {
            type_identity: "mutual-grant".into(),
            certificate: encode_mathematical_certificate(&arena, &cert).unwrap(),
        };
        let key = mathematical_carrier_key(&arena, &cert).unwrap();
        let check = |given: &BTreeSet<u32>| {
            verify_mathematical_proof_actual(
                &actual,
                "mutual-grant",
                &key,
                given,
                &mut Budget::default(),
            )
        };
        check(&grants).unwrap();
        for given in [BTreeSet::new(), BTreeSet::from([1])] {
            assert!(
                matches!(check(&given), Err(MathematicalProofActualError::UngrantedAssumptions(ref missing)) if missing == &grants)
            );
        }
    }

    // B's only branch returns the recursive answer for its A field.
    // Observing One forces the sibling call to select A's method.
    let two = arena.insert(Term::Two);
    let answer = arena.insert(Term::TwoOne);
    let motive_a = arena.insert(Term::Lambda {
        domain: a,
        body: two,
    });
    let bx = apply(&mut arena, b, &[zero]);
    let inner = arena.insert(Term::Lambda {
        domain: bx,
        body: two,
    });
    let motive_b = arena.insert(Term::Lambda {
        domain: index_ty,
        body: inner,
    });
    let ih = arena.insert(Term::Lambda {
        domain: two,
        body: zero,
    });
    let minor_a_field = arena.insert(Term::Lambda {
        domain: a,
        body: ih,
    });
    let minor_b = arena.insert(Term::Lambda {
        domain: index_ty,
        body: minor_a_field,
    });
    let ctor_a = constant(&mut arena, 5, vec![]);
    let ctor_b = constant(&mut arena, 6, vec![]);
    let major = apply(&mut arena, ctor_b, &[zero, ctor_a]);
    let rec_b = constant(&mut arena, 8, vec![Level::Constant(0)]);
    let fold = apply(
        &mut arena,
        rec_b,
        &[motive_a, motive_b, answer, minor_b, zero, major],
    );
    let head = weak_head_normalize(&mut arena, &signature, fold, &mut Budget::default()).unwrap();
    assert_eq!(arena.get(head), Term::TwoOne);
    println!("Both recursors require only grant 0; B reduces through its A sibling to One.");
}
