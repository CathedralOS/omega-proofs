// A grant for the universal assumption and a closed polymorphic identity
// exercise different receiver rules, even though their types share a binder.
use mathematical_kernel::{
    Budget, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle, certificate_assumption_closure, verify_mathematical_certificate,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, decode_mathematical_certificate,
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};

#[derive(Clone, Copy)]
enum Goal {
    Universal,
    Identity,
    Declaration(u32),
}

struct Types {
    level: u32,
    sort: TermHandle,
    parameter: TermHandle,
    universal: TermHandle,
    identity: TermHandle,
}

impl Types {
    fn new(a: &mut TermArena, level: u32) -> Self {
        let sort = a.insert(Term::Sort(Sort::Type(Level::Constant(level))));
        let parameter = a.insert(Term::Variable(0));
        let universal = a.insert(Term::Pi {
            domain: sort,
            codomain: parameter,
        });
        let outer = a.insert(Term::Variable(1));
        let arrow = a.insert(Term::Pi {
            domain: parameter,
            codomain: outer,
        });
        let identity = a.insert(Term::Pi {
            domain: sort,
            codomain: arrow,
        });
        Self {
            level,
            sort,
            parameter,
            universal,
            identity,
        }
    }

    fn goal(&self, arena: &mut TermArena, goal: Goal) -> TermHandle {
        match goal {
            Goal::Universal => self.universal,
            Goal::Identity => self.identity,
            Goal::Declaration(index) => name(arena, index),
        }
    }
}

fn name(a: &mut TermArena, index: u32) -> TermHandle {
    a.insert(Term::Constant {
        declaration: index,
        levels: vec![],
    })
}

fn identity(a: &mut TermArena, t: &Types) -> TermHandle {
    // Under the second lambda, variable zero names x in x : P.
    let body = a.insert(Term::Lambda {
        domain: t.parameter,
        body: t.parameter,
    });
    a.insert(Term::Lambda {
        domain: t.sort,
        body,
    })
}

fn return_type(a: &mut TermArena, t: &Types) -> TermHandle {
    a.insert(Term::Lambda {
        domain: t.sort,
        body: t.parameter,
    })
}

fn declarations(a: &mut TermArena, t: &Types) -> Vec<Declaration> {
    let one = name(a, 1);
    let two = name(a, 2);
    // Ordinal zero deliberately has the same type as ordinal one. Only one
    // supplies the bodies of the two transparent definitions.
    vec![
        Declaration::assumption(0, t.universal),
        Declaration::assumption(0, t.universal),
        Declaration::definition(0, t.universal, one),
        Declaration::definition(0, t.universal, two),
    ]
}

// Row 5 reduces to the universal type through two definitions and a beta
// step. Its discarded argument names row 0, which the original goal retains.
fn alias_declarations(a: &mut TermArena, t: &Types) -> Vec<Declaration> {
    let mut rows = declarations(a, t);
    let sort = a.insert(Term::Sort(Sort::Type(Level::Constant(
        t.level.checked_add(1).unwrap(),
    ))));
    rows.push(Declaration::definition(0, sort, t.universal));
    let body = name(a, 4);
    let function = a.insert(Term::Lambda {
        domain: t.universal,
        body,
    });
    let argument = name(a, 0);
    let alias = a.insert(Term::Apply { function, argument });
    rows.push(Declaration::definition(0, sort, alias));
    rows
}

struct Submission {
    proof: ProofTerm,
    key: Vec<u8>,
}

impl Submission {
    fn build(
        level: u32,
        signature: impl Fn(&mut TermArena, &Types) -> Vec<Declaration>,
        witness: impl FnOnce(&mut TermArena, &Types) -> TermHandle,
        goal: Goal,
        required: &[u32],
    ) -> Self {
        let mut a = TermArena::new();
        let t = Types::new(&mut a, level);
        let rows = signature(&mut a, &t);
        let term = witness(&mut a, &t);
        let expected = t.goal(&mut a, goal);
        let c = MathematicalCertificate::with_signature(rows, vec![], term, expected);
        assert_eq!(
            certificate_assumption_closure(&a, &c),
            required.iter().copied().collect()
        );
        let proof = ProofTerm::Mathematical {
            type_identity: "universal-grants".into(),
            certificate: encode_mathematical_certificate(&a, &c).unwrap(),
        };

        let mut caller = TermArena::new();
        caller.insert(Term::TwoOne);
        let t = Types::new(&mut caller, level);
        let rows = signature(&mut caller, &t);
        let ty = t.goal(&mut caller, goal);
        let wanted = MathematicalCertificate::with_signature(rows, vec![], ty, ty);
        let key = mathematical_carrier_key(&caller, &wanted).unwrap();
        Self { proof, key }
    }

    fn verify(&self, grants: &[u32]) -> Result<(), Error> {
        verify_mathematical_proof_actual(
            &self.proof,
            "universal-grants",
            &self.key,
            &grants.iter().copied().collect(),
            &mut Budget::default(),
        )
    }
}

#[path = "support/granted_eta.rs"]
mod granted_eta;

fn main() {
    granted_eta::check();
    for level in [0, 2] {
        let empty = |_: &mut TermArena, _: &Types| Vec::new();
        let good = Submission::build(level, empty, identity, Goal::Identity, &[]);
        good.verify(&[]).unwrap();

        // Returning P itself is well typed as a type. It does not supply a value of P.
        let wrong = Submission::build(level, empty, return_type, Goal::Universal, &[]);
        assert!(matches!(
            wrong.verify(&[]),
            Err(Error::Kernel(CoreError::TypeMismatch { .. }))
        ));
        // Follow the diagnostic handles in the same arena that checked them.
        let ProofTerm::Mathematical { certificate, .. } = &wrong.proof else {
            unreachable!()
        };
        let mut decoded = decode_mathematical_certificate(certificate).unwrap();
        let result = verify_mathematical_certificate(
            &mut decoded.arena,
            &decoded.certificate,
            &mut Budget::default(),
        );
        let Err(CoreError::TypeMismatch { expected, actual }) = result else {
            panic!("expected a mismatch in the lambda body, got {result:?}");
        };
        assert_eq!(decoded.arena.get(expected), Term::Variable(0));
        assert_eq!(
            decoded.arena.get(actual),
            Term::Sort(Sort::Type(Level::Constant(level)))
        );
        let retargeted = Submission {
            proof: good.proof,
            key: wrong.key,
        };
        assert!(matches!(
            retargeted.verify(&[]),
            Err(Error::KernelCarrierMismatch)
        ));

        for witness in [1, 3] {
            let proof = Submission::build(
                level,
                declarations,
                |a, _| name(a, witness),
                Goal::Universal,
                &[1],
            );
            for grants in [&[][..], &[0][..], &[0, 2, 3][..]] {
                assert!(
                    matches!(proof.verify(grants), Err(Error::UngrantedAssumptions(ref g)) if g == &BTreeSet::from([1]))
                );
            }
            proof.verify(&[1]).unwrap();
        }
        let alias = Submission::build(
            level,
            alias_declarations,
            |a, _| name(a, 3),
            Goal::Declaration(5),
            &[0, 1],
        );
        for (grants, missing) in [
            (&[][..], &[0, 1][..]),
            (&[0][..], &[1][..]),
            (&[1][..], &[0][..]),
        ] {
            assert!(matches!(
                alias.verify(grants),
                Err(Error::UngrantedAssumptions(ref actual)) if actual == &missing.iter().copied().collect()
            ));
        }
        alias.verify(&[0, 1]).unwrap();
        let direct = Submission::build(
            level,
            alias_declarations,
            |a, _| name(a, 3),
            Goal::Universal,
            &[1],
        );
        // The two goals compute to the same type but identify distinct requests.
        let retargeted = Submission {
            proof: alias.proof,
            key: direct.key,
        };
        assert!(matches!(
            retargeted.verify(&[0, 1]),
            Err(Error::KernelCarrierMismatch)
        ));
    }
    println!("Universal grants: both literal levels matched all receiver decisions.");
}
