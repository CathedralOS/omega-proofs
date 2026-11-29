use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    infer_type,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_codec::{
    MathematicalProofActualError as Error, encode_mathematical_certificate,
    mathematical_carrier_key, verify_mathematical_proof_actual,
};

fn universe(strict: bool, n: u32) -> Term {
    let l = Level::Constant(n);
    Term::Sort(if strict {
        Sort::Strict(l)
    } else {
        Sort::Type(l)
    })
}

#[derive(Clone)]
struct Function {
    domain: Term,
    result: Term,
    arity: u32,
}
impl Function {
    fn rows(&self, arena: &mut TermArena) -> Vec<Declaration> {
        let d = arena.insert(self.domain.clone());
        let c = arena.insert(self.result.clone());
        let ty = arena.insert(Term::Pi {
            domain: d,
            codomain: c,
        });
        vec![
            Declaration::assumption(0, ty),
            Declaration::assumption(self.arity, ty),
        ]
    }
}

fn refusal(
    f: &Function,
    arg: Term,
    goal: Term,
    request: Term,
    ordinal: u32,
    grants: &[u32],
) -> Option<Error> {
    let mut arena = TermArena::new();
    let rows = f.rows(&mut arena);
    let name = arena.insert(Term::Constant {
        declaration: ordinal,
        levels: vec![],
    });
    let arg = arena.insert(arg);
    let term = arena.insert(Term::Apply {
        function: name,
        argument: arg,
    });
    let goal = arena.insert(goal);
    let cert = MathematicalCertificate::with_signature(rows, vec![], term, goal);
    let actual = ProofTerm::Mathematical {
        type_identity: "application".into(),
        certificate: encode_mathematical_certificate(&arena, &cert).unwrap(),
    };
    let mut caller = TermArena::new();
    caller.insert(Term::TwoOne);
    let chosen_rows = f.rows(&mut caller);
    let request = caller.insert(request);
    let chosen = MathematicalCertificate::with_signature(chosen_rows, vec![], request, request);
    let key = mathematical_carrier_key(&caller, &chosen).unwrap();
    verify_mathematical_proof_actual(
        &actual,
        "application",
        &key,
        &grants.iter().copied().collect(),
        &mut Budget::default(),
    )
    .err()
}
fn main() {
    // f : (A : Type 1) → A. A successful application to Type 0 returns the
    // actual argument handle. Saving Type 1 in place of the codomain would
    // instead return the handle for the function's domain.
    let mut arena = TermArena::new();
    let domain = arena.insert(universe(false, 1));
    let fiber = arena.insert(Term::Variable(0));
    let pi = arena.insert(Term::Pi {
        domain,
        codomain: fiber,
    });
    let context = Context::empty().extend(pi);
    let function = arena.insert(Term::Variable(0));
    let argument = arena.insert(universe(false, 0));
    let app = arena.insert(Term::Apply { function, argument });
    assert_eq!(
        infer_type(&mut arena, &context, app, &mut Budget::default()),
        Ok(argument)
    );
    let invalid = arena.insert(Term::TwoZero);
    let bad = arena.insert(Term::Apply {
        function,
        argument: invalid,
    });
    assert!(matches!(
        infer_type(&mut arena, &context, bad, &mut Budget::default()),
        Err(CoreError::ArgumentTypeMismatch { .. })
    ));
    println!(
        "Application inference returned the supplied handle and refused the ill-typed argument."
    );

    let live = Function {
        domain: universe(false, 1),
        result: Term::Variable(0),
        arity: 0,
    };
    for strict in [false, true] {
        let arg = universe(strict, 0);
        let other = universe(!strict, 0);
        assert!(refusal(&live, arg.clone(), arg.clone(), arg.clone(), 1, &[1]).is_none());
        assert!(matches!(
            refusal(&live, arg.clone(), other.clone(), other.clone(), 1, &[1]),
            Some(Error::Kernel(CoreError::TypeMismatch { .. }))
        ));
        assert!(matches!(
            refusal(&live, arg.clone(), arg.clone(), other, 1, &[1]),
            Some(Error::KernelCarrierMismatch)
        ));
        assert!(
            matches!(refusal(&live,arg.clone(),arg.clone(),arg,1,&[0]),Some(Error::UngrantedAssumptions(s)) if s==BTreeSet::from([1]))
        );
    }
    let n = universe(false, 0);
    assert!(matches!(
        refusal(&live, Term::Two, n.clone(), n.clone(), 1, &[1]),
        Some(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
    ));
    assert!(matches!(
        refusal(&live, n.clone(), n.clone(), n.clone(), 2, &[2]),
        Some(Error::Kernel(CoreError::UnknownDeclaration {
            declaration: 2,
            signature_len: 2
        }))
    ));
    let mut bad = live.clone();
    bad.arity = 1;
    assert!(matches!(
        refusal(&bad, n.clone(), n.clone(), n.clone(), 1, &[1]),
        Some(Error::Kernel(CoreError::DeclarationArityMismatch {
            declaration: 1,
            expected: 1,
            supplied: 0
        }))
    ));
    let mut open = live.clone();
    open.result = Term::Variable(1);
    assert!(matches!(
        refusal(&open, n.clone(), n.clone(), n, 1, &[1]),
        Some(Error::Kernel(CoreError::UnboundVariable {
            index: 1,
            context_depth: 1
        }))
    ));
    let constant = Function {
        domain: Term::Two,
        result: Term::Empty,
        arity: 0,
    };
    assert!(refusal(&constant, Term::TwoZero, Term::Empty, Term::Empty, 1, &[1]).is_none());
    assert!(matches!(
        refusal(&constant, Term::TwoOne, Term::Two, Term::Two, 1, &[1]),
        Some(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    println!("Dependent application: 14 public receiver decisions matched.");
}
