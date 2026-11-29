mod module;

use mathematical_kernel::{
    Budget, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_wire::{
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};

// Both sides construct the same small family: a type P, a named inhabitant h : P,
// and a request that either authorizes the whole dependency closure or omits a grant.
fn main() {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    if let [kind, received, trusted] = args.as_slice() {
        assert!(
            kind == "integer" || kind == "bool",
            "expected integer or bool"
        );
        module::check(received.as_ref(), trusted.as_ref(), kind == "integer").unwrap();
        return;
    }
    assert!(
        args.is_empty(),
        "usage: omega-admission-check [bool|integer received.psi trusted.psi]"
    );
    let mut arena = TermArena::new();
    let sort = arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))));
    let constant = |declaration| Term::Constant {
        declaration,
        levels: vec![],
    };
    let p = arena.insert(constant(0));
    let h = arena.insert(constant(1));
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let signature = vec![
        Declaration::assumption(0, sort),
        Declaration::assumption(0, p),
    ];
    let reference = MathematicalCertificate::with_signature(signature.clone(), vec![], h, p);
    let expected = mathematical_carrier_key(&arena, &reference).unwrap();
    let other = MathematicalCertificate::with_signature(signature.clone(), vec![], zero, two);
    let other_key = mathematical_carrier_key(&arena, &other).unwrap();

    for source_matches in [false, true] {
        for goal_matches in [false, true] {
            for closed in [false, true] {
                for typed in [false, true] {
                    let term = if typed { h } else { zero };
                    let context = if closed { vec![] } else { vec![two] };
                    let cert = MathematicalCertificate::with_signature(
                        signature.clone(),
                        context,
                        term,
                        p,
                    );
                    let actual = ProofTerm::Mathematical {
                        type_identity: "P".into(),
                        certificate: encode_mathematical_certificate(&arena, &cert).unwrap(),
                    };
                    for mask in 0..4 {
                        let granted = (0..2)
                            .filter(|i| mask & (1 << i) != 0)
                            .collect::<BTreeSet<_>>();
                        let ok = verify_mathematical_proof_actual(
                            &actual,
                            if source_matches { "P" } else { "other" },
                            if goal_matches { &expected } else { &other_key },
                            &granted,
                            &mut Budget::default(),
                        )
                        .is_ok();
                        println!("{source_matches} {goal_matches} {closed} {typed} {mask} {ok}");
                    }
                }
            }
        }
    }
}
