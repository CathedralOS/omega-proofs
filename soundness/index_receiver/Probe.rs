use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle, check_signature, declare_inductive_family, infer_sort,
    verify_mathematical_certificate, weak_head_normalize,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_wire::{
    MathematicalProofActualError as Error, decode_mathematical_certificate,
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};

type H = TermHandle;
const THEOREM: &str = "DependentIndexFold";
fn apply(a: &mut TermArena, mut f: H, args: &[H]) -> H {
    for &argument in args {
        f = a.insert(Term::Apply {
            function: f,
            argument,
        });
    }
    f
}
fn pi(a: &mut TermArena, ds: &[H], mut codomain: H) -> H {
    for &domain in ds.iter().rev() {
        codomain = a.insert(Term::Pi { domain, codomain });
    }
    codomain
}
fn lam(a: &mut TermArena, ds: &[H], mut body: H) -> H {
    for &domain in ds.iter().rev() {
        body = a.insert(Term::Lambda { domain, body });
    }
    body
}
fn global(a: &mut TermArena, declaration: u32, levels: Vec<Level>) -> H {
    a.insert(Term::Constant {
        declaration,
        levels,
    })
}
fn diagonal(a: &mut TermArena, ty: H, x: H) -> H {
    a.insert(Term::Id {
        ty,
        left: x,
        right: x,
    })
}

struct Example {
    a: TermArena,
    signature: Vec<Declaration>,
    bit: H,
    zero: H,
    one: H,
    constructors: [H; 2],
    fold: H,
}
impl Example {
    fn new() -> Self {
        Self::build(false)
    }
    fn build(fixed_zero_witness: bool) -> Self {
        let mut a = TermArena::new();
        let u = a.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let bit = a.insert(Term::Two);
        let zero = a.insert(Term::TwoZero);
        let one = a.insert(Term::TwoOne);
        let x = a.insert(Term::Variable(0));
        let y = a.insert(Term::Variable(1));
        let z = a.insert(Term::Variable(2));
        let path = diagonal(&mut a, bit, x);
        let family = global(&mut a, 0, vec![]);
        let family_ty = pi(&mut a, &[bit, path], u);
        let result = apply(&mut a, family, &[y, x]);
        let canonical = pi(&mut a, &[bit, path], result);
        let mut signature =
            declare_inductive_family(&mut a, 0, 0, 0, family_ty, &[canonical, canonical]);
        // A discarded closed bit conceals the entire first constructor telescope.
        let telescope = lam(&mut a, &[bit], canonical);
        signature[1].ty = apply(&mut a, telescope, &[one]);
        // In the second return type q : Id Two b b.  Beta exposes F b p.
        let path_under_p = diagonal(&mut a, bit, y);
        let family_bq = apply(&mut a, family, &[z, x]);
        let at_q = lam(&mut a, &[path_under_p], family_bq);
        let return_witness = if fixed_zero_witness {
            a.insert(Term::Refl {
                ty: bit,
                value: zero,
            })
        } else {
            x
        };
        let hidden_return = apply(&mut a, at_q, &[return_witness]);
        signature[2].ty = pi(&mut a, &[bit, path], hidden_return);
        let constructors = [global(&mut a, 1, vec![]), global(&mut a, 2, vec![])];
        let rec = global(&mut a, 3, vec![Level::Constant(0)]);
        let motive = lam(&mut a, &[bit, path, result], bit);
        let left_branch = lam(&mut a, &[bit, path], zero);
        let right_branch = lam(&mut a, &[bit, path], one);
        let fold = apply(&mut a, rec, &[motive, left_branch, right_branch]);
        Self {
            a,
            signature,
            bit,
            zero,
            one,
            constructors,
            fold,
        }
    }
    fn literal(&self, b: bool) -> H {
        if b { self.one } else { self.zero }
    }
    fn path(&mut self, b: bool) -> H {
        let value = self.literal(b);
        self.a.insert(Term::Refl {
            ty: self.bit,
            value,
        })
    }
    fn expression(&mut self, c: Case) -> H {
        let major_index = self.literal(c.major_bit);
        let field = self.path(c.field_bit);
        let major = apply(
            &mut self.a,
            self.constructors[usize::from(c.right)],
            &[major_index, field],
        );
        let index = self.literal(c.target_bit);
        let path = self.path(c.target_path);
        apply(&mut self.a, self.fold, &[index, path, major])
    }
    fn goal(&mut self, c: Case, rhs: bool) -> H {
        let left = self.expression(c);
        let right = self.literal(rhs);
        self.a.insert(Term::Id {
            ty: self.bit,
            left,
            right,
        })
    }
}

// Separate values select the index at the constructor, the witness supplied to
// that constructor, and the two indices supplied to the recursor.
#[derive(Clone, Copy)]
struct Case {
    right: bool,
    major_bit: bool,
    field_bit: bool,
    target_bit: bool,
    target_path: bool,
}
impl Case {
    const fn valid(right: bool, b: bool) -> Self {
        Self {
            right,
            major_bit: b,
            field_bit: b,
            target_bit: b,
            target_path: b,
        }
    }
}
fn request(c: Case, rhs: bool) -> Vec<u8> {
    let mut e = Example::new();
    let goal = e.goal(c, rhs);
    let requested = MathematicalCertificate::with_signature(e.signature, vec![], goal, goal);
    mathematical_carrier_key(&e.a, &requested).unwrap()
}
fn submit(c: Case, rhs: bool) -> ProofTerm {
    let mut e = Example::new();
    let goal = e.goal(c, rhs);
    let value = e.literal(c.right);
    let proof = e.a.insert(Term::Refl { ty: e.bit, value });
    let cert = MathematicalCertificate::with_signature(e.signature, vec![], proof, goal);
    ProofTerm::Mathematical {
        type_identity: THEOREM.into(),
        certificate: encode_mathematical_certificate(&e.a, &cert).unwrap(),
    }
}
#[expect(
    clippy::result_large_err,
    reason = "the public receiver fixes the error type"
)]
fn receive(payload: &ProofTerm, key: &[u8]) -> Result<(), Error> {
    verify_mathematical_proof_actual(
        payload,
        THEOREM,
        key,
        &BTreeSet::new(),
        &mut Budget::default(),
    )
}

fn typed_equation(c: Case, rhs: bool) {
    let mut e = Example::new();
    let sig = check_signature(&mut e.a, &e.signature, &mut Budget::default()).unwrap();
    let goal = e.goal(c, rhs);
    infer_sort(
        &mut e.a,
        &Context::empty().with_signature(sig.clone()),
        goal,
        &mut Budget::default(),
    )
    .unwrap();
    let folded = e.expression(c);
    let result = weak_head_normalize(&mut e.a, &sig, folded, &mut Budget::default()).unwrap();
    assert_eq!(
        e.a.get(result),
        if c.right { Term::TwoOne } else { Term::TwoZero }
    );
}

fn wrong_index(name: &str, c: Case, major: bool) {
    let payload = submit(c, c.right);
    let key = request(c, c.right);
    assert!(matches!(
        receive(&payload, &key),
        Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
    ));
    let ProofTerm::Mathematical { certificate, .. } = payload else {
        unreachable!()
    };
    let mut decoded = decode_mathematical_certificate(&certificate).unwrap();
    let failure = verify_mathematical_certificate(
        &mut decoded.arena,
        &decoded.certificate,
        &mut Budget::default(),
    )
    .unwrap_err();
    let CoreError::ArgumentTypeMismatch { expected, actual } = failure else {
        panic!("{name}: {failure:?}")
    };
    let a = &mut decoded.arena;
    let bit = a.insert(Term::Two);
    let zero = a.insert(Term::TwoZero);
    let one = a.insert(Term::TwoOne);
    let family = global(a, 0, vec![]);
    // The major control demands F zero rzero; both witness controls demand Id Two one one.
    for (got, first) in [(expected, !major), (actual, major)] {
        let b = if first { one } else { zero };
        let want = if major {
            let p = a.insert(Term::Refl { ty: bit, value: b });
            apply(a, family, &[b, p])
        } else {
            diagonal(a, bit, b)
        };
        let sig =
            check_signature(a, &decoded.certificate.signature, &mut Budget::default()).unwrap();
        let form = weak_head_normalize(a, &sig, got, &mut Budget::default()).unwrap();
        assert!(
            a.structurally_equal(form, want),
            "{name}: {:?} vs {:?}",
            a.get(form),
            a.get(want)
        );
    }
    println!("{name}: ArgumentTypeMismatch, both dependent types confirmed");
}

fn invalid_return(producer: bool) -> (TermArena, MathematicalCertificate) {
    let mut e = Example::build(true);
    let goal = diagonal(&mut e.a, e.bit, e.zero);
    let refl0 = e.a.insert(Term::Refl {
        ty: e.bit,
        value: e.zero,
    });
    let witness = if producer { refl0 } else { goal };
    (
        e.a,
        MathematicalCertificate::with_signature(e.signature, vec![], witness, goal),
    )
}
fn reject_invalid_return() {
    let (a, supplied) = invalid_return(true);
    let (caller, requested) = invalid_return(false);
    let key = mathematical_carrier_key(&caller, &requested).unwrap();
    let payload = ProofTerm::Mathematical {
        type_identity: THEOREM.into(),
        certificate: encode_mathematical_certificate(&a, &supplied).unwrap(),
    };
    assert!(matches!(
        receive(&payload, &key),
        Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
    ));
    let mut a = a;
    let fail = mathematical_kernel::check_signature_with_attribution(
        &mut a,
        &supplied.signature,
        &mut Budget::default(),
    )
    .expect_err("ill-typed return index");
    assert_eq!(fail.declaration, 2);
    let CoreError::ArgumentTypeMismatch { expected, actual } = fail.error else {
        panic!("{:?}", fail.error)
    };
    let bit = a.insert(Term::Two);
    let b = a.insert(Term::Variable(1));
    let z = a.insert(Term::TwoZero);
    let required = diagonal(&mut a, bit, b);
    let supplied = diagonal(&mut a, bit, z);
    assert!(a.structurally_equal(expected, required) && a.structurally_equal(actual, supplied));
    println!(
        "constructor declaration 2: ArgumentTypeMismatch, expected Id Two b b, received Id Two zero zero"
    );
}
fn main() {
    reject_invalid_return();
    for right in [false, true] {
        for b in [false, true] {
            let case = Case::valid(right, b);
            typed_equation(case, right);
            let payload = submit(case, right);
            receive(&payload, &request(case, right)).unwrap();
            assert!(matches!(
                receive(&payload, &request(case, !right)),
                Err(Error::KernelCarrierMismatch)
            ));
            typed_equation(case, !right);
            assert!(matches!(
                receive(&submit(case, !right), &request(case, !right)),
                Err(Error::Kernel(CoreError::TypeMismatch { .. }))
            ));
            println!(
                "branch={right} index={b}: computed {right}, accepted; false equation TypeMismatch; changed request KernelCarrierMismatch"
            );
        }
    }
    let right = Case::valid(true, true);
    wrong_index(
        "constructor witness",
        Case {
            field_bit: false,
            ..right
        },
        false,
    );
    wrong_index(
        "recursor index",
        Case {
            target_path: false,
            ..right
        },
        false,
    );
    wrong_index(
        "major family",
        Case {
            target_bit: false,
            target_path: false,
            ..right
        },
        true,
    );
    println!("Dependent index receiver: all checks passed");
}
