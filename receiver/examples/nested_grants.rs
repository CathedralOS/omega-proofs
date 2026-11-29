use mathematical_kernel::{
    Budget, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena, TermHandle,
    certificate_assumption_closure,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError, encode_mathematical_certificate, mathematical_carrier_key,
    verify_mathematical_proof_actual,
};

fn packet(input: &str, arena: &mut TermArena) -> (MathematicalCertificate, BTreeSet<u32>) {
    let mut handles = Vec::<TermHandle>::new();
    let mut signature = Vec::new();
    let mut judgment = None;
    let mut grants = None;
    for line in input.lines() {
        let fields = line.split_whitespace().collect::<Vec<_>>();
        let handle = |v: &str| handles[v.parse::<usize>().unwrap()];
        let number = |v: &str| v.parse::<u32>().unwrap();
        match *fields.as_slice() {
            ["term", op, ref args @ ..] => {
                let term = match (op, args) {
                    ("sort", [i]) => Term::Sort(Sort::Type(Level::Constant(number(i)))),
                    ("var", [i]) => Term::Variable(number(i)),
                    ("constant", [i]) => Term::Constant {
                        declaration: number(i),
                        levels: vec![],
                    },
                    ("pi", [a, b]) => Term::Pi {
                        domain: handle(a),
                        codomain: handle(b),
                    },
                    ("lambda", [a, b]) => Term::Lambda {
                        domain: handle(a),
                        body: handle(b),
                    },
                    ("apply", [f, a]) => Term::Apply {
                        function: handle(f),
                        argument: handle(a),
                    },
                    _ => panic!("invalid term: {line}"),
                };
                handles.push(arena.insert(term));
            }
            ["declaration", ty, body] => signature.push(if body == "-" {
                Declaration::assumption(0, handle(ty))
            } else {
                Declaration::definition(0, handle(ty), handle(body))
            }),
            ["judgment", w, t] => assert!(judgment.replace((handle(w), handle(t))).is_none()),
            ["grants", ref entries @ ..] => {
                assert!(
                    grants
                        .replace(entries.iter().map(|v| number(v)).collect())
                        .is_none()
                );
            }
            _ => panic!("unexpected row: {line}"),
        }
    }
    let (witness, expected) = judgment.unwrap();
    (
        MathematicalCertificate::with_signature(signature, vec![], witness, expected),
        grants.unwrap(),
    )
}

fn main() {
    let input = std::fs::read_to_string(std::env::args_os().nth(1).unwrap()).unwrap();
    let mut sender = TermArena::new();
    let (certificate, required) = packet(&input, &mut sender);
    assert_eq!(
        certificate_assumption_closure(&sender, &certificate),
        required
    );
    let actual = ProofTerm::Mathematical {
        type_identity: "dependent".into(),
        certificate: encode_mathematical_certificate(&sender, &certificate).unwrap(),
    };
    let mut caller = TermArena::new();
    caller.insert(Term::Two);
    let (mut request, _) = packet(&input, &mut caller);
    let key = mathematical_carrier_key(&caller, &request).unwrap();
    let mut accepted = 0;
    let mut refused = 0;
    let count = u32::try_from(request.signature.len()).unwrap();
    for mask in 0..1_u32.checked_shl(count).unwrap() {
        let grants = (0..count).filter(|i| mask & (1 << i) != 0).collect();
        let missing: BTreeSet<_> = required.difference(&grants).copied().collect();
        let verdict = verify_mathematical_proof_actual(
            &actual,
            "dependent",
            &key,
            &grants,
            &mut Budget::default(),
        );
        if missing.is_empty() {
            verdict.unwrap();
            accepted += 1;
        } else {
            assert!(
                matches!(verdict, Err(MathematicalProofActualError::UngrantedAssumptions(gaps)) if gaps == missing)
            );
            refused += 1;
        }
    }
    request.expected = caller.insert(Term::Constant {
        declaration: 0,
        levels: vec![],
    });
    let changed = mathematical_carrier_key(&caller, &request).unwrap();
    assert!(matches!(
        verify_mathematical_proof_actual(
            &actual,
            "dependent",
            &changed,
            &required,
            &mut Budget::default()
        ),
        Err(MathematicalProofActualError::KernelCarrierMismatch)
    ));
    println!("Nested grants: {accepted} accepted, {refused} refused, changed request refused.");
}
