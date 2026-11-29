use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle, check_signature_with_attribution, infer_sort, infer_type,
    verify_mathematical_certificate,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use terminal_wire::{
    MathematicalProofActualError as Error, decode_mathematical_certificate,
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};

type H = TermHandle;
const ID: &str = "FormationSort";
static ACCEPTED: AtomicUsize = AtomicUsize::new(0);
static REFUSED: AtomicUsize = AtomicUsize::new(0);
#[derive(Clone, Copy, Debug)]
enum Binder {
    Pi,
    Sigma,
}
#[derive(Clone, Copy, Debug)]
enum Kind {
    Relevant,
    Strict,
}
use Kind::{Relevant as R, Strict as S};
impl Kind {
    fn sort(self, l: Level) -> Sort {
        match self {
            R => Sort::Type(l),
            S => Sort::Strict(l),
        }
    }
    fn flip(self) -> Self {
        match self {
            R => S,
            S => R,
        }
    }
    fn universe_domain(self, a: &mut TermArena, l: Level) -> H {
        let ty = a.insert(Term::Sort(Sort::Type(l)));
        match self {
            R => ty,
            S => a.insert(Term::Squash { ty }),
        }
    }
}
impl Binder {
    fn build(self, a: &mut TermArena, domain: H, codomain: H) -> H {
        a.insert(match self {
            Self::Pi => Term::Pi { domain, codomain },
            Self::Sigma => Term::Sigma { domain, codomain },
        })
    }
}
#[derive(Clone, Copy, Debug)]
struct Row(Binder, Kind, Kind, Kind);
use Binder::{Pi, Sigma};
const TABLE: [Row; 8] = [
    Row(Pi, R, R, R),
    Row(Pi, R, S, S),
    Row(Pi, S, R, R),
    Row(Pi, S, S, S),
    Row(Sigma, R, R, R),
    Row(Sigma, R, S, R),
    Row(Sigma, S, R, R),
    Row(Sigma, S, S, S),
];
fn successor_parameter() -> Level {
    Level::Successor(Box::new(Level::Parameter(0)))
}
fn max_level(a: Level, b: Level) -> Level {
    Level::Maximum(Box::new(a), Box::new(b))
}
fn expected_level() -> Level {
    max_level(successor_parameter(), Level::Constant(3))
}
fn formation(a: &mut TermArena, row: Row, u: Level) -> H {
    let domain = row.1.universe_domain(a, u);
    let codomain = row.2.universe_domain(a, Level::Constant(2));
    row.0.build(a, domain, codomain)
}
fn certificate(
    a: &mut TermArena,
    signature: Vec<Declaration>,
    term: H,
    expected: Sort,
) -> MathematicalCertificate {
    let expected = a.insert(Term::Sort(expected));
    MathematicalCertificate::with_signature(signature, vec![], term, expected)
}
#[derive(Clone, Copy)]
enum Annotation {
    Reordered,
    ConstantOnly,
    ParameterOnly,
    WrongKind,
}
fn poly_box(
    row: Row,
    u: u32,
    annotation: Annotation,
    requested: Sort,
    caller: bool,
) -> (TermArena, MathematicalCertificate) {
    let mut a = TermArena::new();
    let body = formation(&mut a, row, Level::Parameter(0));
    let declared = match annotation {
        // This syntax intentionally reverses the source of the maximum operands.
        Annotation::Reordered => row
            .3
            .sort(max_level(Level::Constant(3), successor_parameter())),
        Annotation::ConstantOnly => row.3.sort(Level::Constant(3)),
        Annotation::ParameterOnly => row.3.sort(successor_parameter()),
        Annotation::WrongKind => row.3.flip().sort(expected_level()),
    };
    let ty = a.insert(Term::Sort(declared));
    let signature = vec![Declaration::definition(1, ty, body)];
    let term = if caller {
        a.insert(Term::Sort(requested.clone()))
    } else {
        a.insert(Term::Constant {
            declaration: 0,
            levels: vec![Level::Constant(u)],
        })
    };
    let proof = certificate(&mut a, signature, term, requested);
    (a, proof)
}
fn key(a: &TermArena, c: &MathematicalCertificate) -> Vec<u8> {
    mathematical_carrier_key(a, c).unwrap()
}
fn encode(a: &TermArena, c: &MathematicalCertificate) -> ProofTerm {
    ProofTerm::Mathematical {
        type_identity: ID.into(),
        certificate: encode_mathematical_certificate(a, c).unwrap(),
    }
}
#[expect(
    clippy::result_large_err,
    reason = "the public receiver defines its error type"
)]
fn receive(payload: &ProofTerm, request: &[u8]) -> Result<(), Error> {
    let result = verify_mathematical_proof_actual(
        payload,
        ID,
        request,
        &BTreeSet::new(),
        &mut Budget::default(),
    );
    let counter = if result.is_ok() { &ACCEPTED } else { &REFUSED };
    counter.fetch_add(1, Ordering::Relaxed);
    result
}
fn table() {
    for row in TABLE {
        let mut a = TermArena::new();
        let symbolic = formation(&mut a, row, Level::Parameter(0));
        let inferred = infer_sort(
            &mut a,
            &Context::with_level_arity(1),
            symbolic,
            &mut Budget::default(),
        )
        .unwrap();
        assert_eq!(
            inferred,
            row.3.sort(expected_level()),
            "{row:?} symbolic syntax"
        );
        let mut poly = certificate(&mut a, vec![], symbolic, row.3.sort(expected_level()));
        poly.level_arity = 1;
        let payload = encode(&a, &poly);
        let ProofTerm::Mathematical {
            certificate: bytes, ..
        } = &payload
        else {
            unreachable!()
        };
        let mut decoded = decode_mathematical_certificate(bytes).unwrap();
        verify_mathematical_certificate(
            &mut decoded.arena,
            &decoded.certificate,
            &mut Budget::default(),
        )
        .unwrap();
        assert!(matches!(
            receive(&payload, &key(&a, &poly)),
            Err(Error::OpenContext)
        ));

        poly.level_arity = 0;
        assert!(matches!(
            receive(&encode(&a, &poly), &key(&a, &poly)),
            Err(Error::Kernel(CoreError::UnboundLevelParameter {
                index: 0,
                arity: 0
            }))
        ));
        for (u, ground) in [(0, 3), (5, 6)] {
            let term = formation(&mut a, row, Level::Constant(u));
            let ground_sort = row.3.sort(Level::Constant(ground));
            assert_eq!(
                infer_sort(&mut a, &Context::empty(), term, &mut Budget::default()).unwrap(),
                ground_sort,
                "{row:?} at {u}"
            );
            let (source, c) = poly_box(row, u, Annotation::Reordered, ground_sort.clone(), false);
            let (caller, wanted) =
                poly_box(row, u, Annotation::Reordered, ground_sort.clone(), true);
            let submitted = encode(&source, &c);
            receive(&submitted, &key(&caller, &wanted)).unwrap();
            for level in [ground - 1, ground + 1] {
                let alternative = row.3.sort(Level::Constant(level));
                let (caller, request) =
                    poly_box(row, u, Annotation::Reordered, alternative.clone(), true);
                let (source, proof) = poly_box(row, u, Annotation::Reordered, alternative, false);
                assert!(matches!(
                    receive(&encode(&source, &proof), &key(&caller, &request)),
                    Err(Error::Kernel(CoreError::TypeMismatch { .. }))
                ));
            }
            let wrong = row.3.flip().sort(Level::Constant(ground));
            let (caller, request) = poly_box(row, u, Annotation::Reordered, wrong.clone(), true);
            let wrong_key = key(&caller, &request);
            assert!(matches!(
                receive(&submitted, &wrong_key),
                Err(Error::KernelCarrierMismatch)
            ));
            let (source, changed) = poly_box(row, u, Annotation::Reordered, wrong, false);
            assert!(matches!(
                receive(&encode(&source, &changed), &wrong_key),
                Err(Error::Kernel(CoreError::TypeMismatch { .. }))
            ));
            println!(
                "{row:?}: u={u}, {ground_sort:?}; opposite kind TypeMismatch, changed request KernelCarrierMismatch"
            );
        }
    }
    println!("sort table: 8 symbolic shapes, 16 ground instances, changed requests rejected");
}
fn rejected_annotations() {
    // Both omitted operands happen to give the correct ground result at the chosen
    // instance. Rejection therefore checks the declaration at arbitrary u.
    for (annotation, u) in [
        (Annotation::ConstantOnly, 0),
        (Annotation::ParameterOnly, 5),
        (Annotation::WrongKind, 0),
    ] {
        let row = Row(Pi, R, S, S);
        let ground = if u == 0 { 3 } else { 6 };
        let expected = S.sort(Level::Constant(ground));
        let (mut a, proof) = poly_box(row, u, annotation, expected.clone(), false);
        let (caller, request) = poly_box(row, u, annotation, expected, true);
        let result = receive(&encode(&a, &proof), &key(&caller, &request));
        assert!(
            matches!(result, Err(Error::Kernel(CoreError::TypeMismatch { .. }))),
            "{result:?}"
        );
        let at = check_signature_with_attribution(&mut a, &proof.signature, &mut Budget::default())
            .unwrap_err();
        assert_eq!(at.declaration, 0);
        assert!(matches!(at.error, CoreError::TypeMismatch { .. }));
    }
    println!("symbolic declaration controls: missing operands and wrong relevance rejected");
}
fn scoped(form: Binder, operand: u32, caller: bool) -> (TermArena, MathematicalCertificate) {
    // In the codomain of the inner binder the context is [b : Two, X : Type 3].
    let mut a = TermArena::new();
    let bit = a.insert(Term::Two);
    let types = a.insert(Term::Sort(Sort::Type(Level::Constant(3))));
    let x = a.insert(Term::Variable(operand));
    let squash = a.insert(Term::Squash { ty: x });
    let inner = form.build(&mut a, types, squash);
    let formed = Pi.build(&mut a, bit, inner);
    let want = match form {
        Pi => S,
        Sigma => R,
    }
    .sort(Level::Constant(4));
    let term = if caller {
        a.insert(Term::Sort(want.clone()))
    } else {
        formed
    };
    let proof = certificate(&mut a, vec![], term, want);
    (a, proof)
}
fn scope() {
    for form in [Pi, Sigma] {
        let (caller, requested) = scoped(form, 0, true);
        let request = key(&caller, &requested);
        for operand in [0, 1, 2] {
            let (mut a, cert) = scoped(form, operand, false);
            let submitted = encode(&a, &cert);
            let result = receive(&submitted, &request);
            match operand {
                0 => result.unwrap(),
                1 => {
                    assert!(
                        matches!(result, Err(Error::Kernel(CoreError::NotASort { .. }))),
                        "{form:?} {result:?}"
                    );
                    let err =
                        infer_sort(&mut a, &Context::empty(), cert.term, &mut Budget::default())
                            .unwrap_err();
                    let CoreError::NotASort { term, actual_type } = err else {
                        panic!("{err:?}")
                    };
                    assert!(matches!(a.get(term), Term::Variable(1)));
                    assert!(matches!(a.get(actual_type), Term::Two));
                }
                2 => assert!(
                    matches!(
                        result,
                        Err(Error::Kernel(CoreError::UnboundVariable {
                            index: 2,
                            context_depth: 2
                        }))
                    ),
                    "{form:?} {result:?}"
                ),
                _ => unreachable!(),
            }
        }
    }
    println!("dependent scope: both binders checked and malformed scopes rejected");
}
fn apply(a: &mut TermArena, function: H, argument: H) -> H {
    a.insert(Term::Apply { function, argument })
}

fn lambda(a: &mut TermArena, domain: H, body: H) -> H {
    a.insert(Term::Lambda { domain, body })
}

// Applying the identity at a chosen type leaves that exact type in the
// inferred result, even when the type itself is a closed beta redex.
fn at_type(a: &mut TermArena, ty: H, value: H) -> H {
    let bound = a.insert(Term::Variable(0));
    let identity = lambda(a, ty, bound);
    apply(a, identity, value)
}

fn bit_equation(a: &mut TermArena, right: Term) -> H {
    let ty = a.insert(Term::Two);
    let left = a.insert(Term::TwoZero);
    let right = a.insert(right);
    a.insert(Term::Id { ty, left, right })
}

fn closed_equation_key(right: Term) -> Vec<u8> {
    let mut caller = TermArena::new();
    let expected = bit_equation(&mut caller, right);
    key(
        &caller,
        &MathematicalCertificate::with_signature(vec![], vec![], expected, expected),
    )
}

fn dependent_application() {
    let mut a = TermArena::new();
    let bit = a.insert(Term::Two);
    let zero = a.insert(Term::TwoZero);
    let one = a.insert(Term::TwoOne);
    let x = a.insert(Term::Variable(0));
    let id_x = a.insert(Term::Id {
        ty: bit,
        left: x,
        right: x,
    });
    let pi = Pi.build(&mut a, bit, id_x);
    // The left child of the outer application must reduce before the Pi
    // appears. The de Bruijn variable inside pi is bound by that Pi.
    let inner = lambda(&mut a, bit, pi);
    let outer = lambda(&mut a, bit, inner);
    let head_redex = apply(&mut a, outer, zero);
    let hidden_pi = apply(&mut a, head_redex, one);
    let refl = a.insert(Term::Refl { ty: bit, value: x });
    let proof_function = lambda(&mut a, bit, refl);
    let function = at_type(&mut a, hidden_pi, proof_function);
    let bit_family = lambda(&mut a, bit, bit);
    let hidden_bit = apply(&mut a, bit_family, one);
    let argument = at_type(&mut a, hidden_bit, zero);
    let context = Context::empty();
    let function_type = infer_type(&mut a, &context, function, &mut Budget::default()).unwrap();
    let argument_type = infer_type(&mut a, &context, argument, &mut Budget::default()).unwrap();
    assert!(a.structurally_equal(function_type, hidden_pi));
    assert!(a.structurally_equal(argument_type, hidden_bit));

    let term = apply(&mut a, function, argument);
    let inferred = infer_type(&mut a, &context, term, &mut Budget::default()).unwrap();
    let exact = a.insert(Term::Id {
        ty: bit,
        left: argument,
        right: argument,
    });
    assert!(a.structurally_equal(inferred, exact));
    let expected = bit_equation(&mut a, Term::TwoZero);
    let cert = MathematicalCertificate::with_signature(vec![], vec![], term, expected);
    let request = closed_equation_key(Term::TwoZero);
    let payload = encode(&a, &cert);
    receive(&payload, &request).unwrap();

    // Two itself is in Type 0. It is well scoped but cannot be an argument of Two.
    let wrong_application = apply(&mut a, function, bit);
    let err = infer_type(&mut a, &context, wrong_application, &mut Budget::default()).unwrap_err();
    let CoreError::ArgumentTypeMismatch {
        expected: domain,
        actual,
    } = err
    else {
        panic!("wrong argument produced {err:?}");
    };
    assert!(a.structurally_equal(domain, bit));
    assert!(matches!(
        a.get(actual),
        Term::Sort(Sort::Type(Level::Constant(0)))
    ));
    let wrong =
        MathematicalCertificate::with_signature(vec![], vec![], wrong_application, expected);
    assert!(matches!(
        receive(&encode(&a, &wrong), &request),
        Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
    ));

    let wrong_request = closed_equation_key(Term::TwoOne);
    assert!(matches!(
        receive(&payload, &wrong_request),
        Err(Error::KernelCarrierMismatch)
    ));
    let wrong_goal = bit_equation(&mut a, Term::TwoOne);
    let false_equation = MathematicalCertificate::with_signature(vec![], vec![], term, wrong_goal);
    assert!(matches!(
        receive(&encode(&a, &false_equation), &wrong_request),
        Err(Error::Kernel(CoreError::TypeMismatch { .. }))
    ));
    println!(
        "dependent application: exact substituted argument, closed equality accepted, three changes rejected"
    );
}

fn main() {
    table();
    rejected_annotations();
    scope();
    dependent_application();
    println!(
        "receiver totals: {} accepted, {} refused",
        ACCEPTED.load(Ordering::Relaxed),
        REFUSED.load(Ordering::Relaxed)
    );
}
