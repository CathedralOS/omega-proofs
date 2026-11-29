use mathematical_kernel::{
    Budget, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle, check_signature, declare_mutual_inductive_family, verify_mathematical_certificate,
    weak_head_normalize,
};
use semantic_vocabulary::ProofTerm;
use std::collections::BTreeSet;
use terminal_wire::{
    MathematicalProofActualError as Error, decode_mathematical_certificate,
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};
mod indexed;

type H = TermHandle;
fn arrow(arena: &mut TermArena, domains: &[H], mut result: H) -> H {
    for &domain in domains.iter().rev() {
        result = arena.insert(Term::Pi {
            domain,
            codomain: result,
        });
    }
    result
}
fn lambda(arena: &mut TermArena, domains: &[H], mut body: H) -> H {
    for &domain in domains.iter().rev() {
        body = arena.insert(Term::Lambda { domain, body });
    }
    body
}
fn apply(arena: &mut TermArena, mut fun: H, args: &[H]) -> H {
    for &argument in args {
        fun = arena.insert(Term::Apply {
            function: fun,
            argument,
        });
    }
    fun
}
fn constant(arena: &mut TermArena, declaration: u32, levels: Vec<Level>) -> H {
    arena.insert(Term::Constant {
        declaration,
        levels,
    })
}

// The two motives deliberately have different result types. A folds to a bit,
// B to an ordered pair of bits. Its last constructor stores a binary function into A.
struct Fixture {
    arena: TermArena,
    signature: Vec<Declaration>,
    two: H,
    zero: H,
    one: H,
    outer: H,
    inner: H,
    a_first: H,
    a_second: H,
    a_from_b: H,
    a_select: H,
    b_pair: H,
    b_branch: H,
    fold_a: H,
    fold_b: H,
}

impl Fixture {
    fn new() -> Self {
        let mut arena = TermArena::new();
        let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let one = arena.insert(Term::TwoOne);
        let outer = arena.insert(Term::Variable(1));
        let inner = arena.insert(Term::Variable(0));
        let a = constant(&mut arena, 0, vec![]);
        let b = constant(&mut arena, 1, vec![]);
        let two_a = arrow(&mut arena, &[two, two], a);
        let b_a = arrow(&mut arena, &[b], a);
        let select_type = arrow(&mut arena, &[two, b, b], a);
        let two_b = arrow(&mut arena, &[two, two], b);
        let function_b = arrow(&mut arena, &[two_a], b);
        let signature = declare_mutual_inductive_family(
            &mut arena,
            0,
            0,
            0,
            &[universe, universe],
            &[
                (0, two_a),
                (0, two_a),
                (0, b_a),
                (0, select_type),
                (1, two_b),
                (1, function_b),
            ],
        );
        let a_first = constant(&mut arena, 2, vec![]);
        let a_second = constant(&mut arena, 3, vec![]);
        let a_from_b = constant(&mut arena, 4, vec![]);
        let a_select = constant(&mut arena, 5, vec![]);
        let b_pair = constant(&mut arena, 6, vec![]);
        let b_branch = constant(&mut arena, 7, vec![]);
        let rec_a = constant(&mut arena, 8, vec![Level::Constant(0)]);
        let rec_b = constant(&mut arena, 9, vec![Level::Constant(0)]);
        let pair = arena.insert(Term::Sigma {
            domain: two,
            codomain: two,
        });
        let motive_a = lambda(&mut arena, &[a], two);
        let motive_b = lambda(&mut arena, &[b], pair);
        let first = lambda(&mut arena, &[two, two], outer);
        let second = lambda(&mut arena, &[two, two], inner);
        let fst = arena.insert(Term::Fst { pair: inner });
        let from_b = lambda(&mut arena, &[b, pair], fst);
        let selector = arena.insert(Term::Variable(4));
        let fst_left = arena.insert(Term::Fst { pair: outer });
        let bit_motive = lambda(&mut arena, &[two], two);
        let select_bit = arena.insert(Term::CaseTwo {
            motive: bit_motive,
            zero_branch: fst_left,
            one_branch: fst,
            scrutinee: selector,
        });
        let select = lambda(&mut arena, &[two, b, b, pair, pair], select_bit);
        let bits = arena.insert(Term::Pair {
            first: outer,
            second: inner,
        });
        let leaf = lambda(&mut arena, &[two, two], bits);
        let ih_type = arrow(&mut arena, &[two, two], two);
        let left_ih = apply(&mut arena, inner, &[zero, one]);
        let right_ih = apply(&mut arena, inner, &[one, zero]);
        let both = arena.insert(Term::Pair {
            first: left_ih,
            second: right_ih,
        });
        let branch = lambda(&mut arena, &[two_a, ih_type], both);
        let spine = [
            motive_a, motive_b, first, second, from_b, select, leaf, branch,
        ];
        let fold_a = apply(&mut arena, rec_a, &spine);
        let fold_b = apply(&mut arena, rec_b, &spine);
        Self {
            arena,
            signature,
            two,
            zero,
            one,
            outer,
            inner,
            a_first,
            a_second,
            a_from_b,
            a_select,
            b_pair,
            b_branch,
            fold_a,
            fold_b,
        }
    }

    fn expression(&mut self, case: Case) -> H {
        match case {
            Case::First | Case::Second => {
                let ctor = if matches!(case, Case::First) {
                    self.a_first
                } else {
                    self.a_second
                };
                let value = apply(&mut self.arena, ctor, &[self.zero, self.one]);
                apply(&mut self.arena, self.fold_a, &[value])
            }
            Case::Select { second } => {
                let first = apply(&mut self.arena, self.b_pair, &[self.zero, self.one]);
                let second_value = apply(&mut self.arena, self.b_pair, &[self.one, self.zero]);
                let tag = if second { self.one } else { self.zero };
                let input = apply(&mut self.arena, self.a_select, &[tag, first, second_value]);
                apply(&mut self.arena, self.fold_a, &[input])
            }
            Case::WrongTargetB => {
                let a = apply(&mut self.arena, self.a_first, &[self.zero, self.one]);
                let pair = apply(&mut self.arena, self.fold_b, &[a]);
                self.arena.insert(Term::Fst { pair })
            }
            Case::FromB | Case::WrongTargetA => {
                let pair = apply(&mut self.arena, self.b_pair, &[self.one, self.zero]);
                let input = if matches!(case, Case::WrongTargetA) {
                    pair
                } else {
                    apply(&mut self.arena, self.a_from_b, &[pair])
                };
                apply(&mut self.arena, self.fold_a, &[input])
            }
            Case::Function { nested, first } => {
                let body = if nested {
                    // f(p,q) = A.fromB(B.pair(q,p)). This crosses B -> A -> B.
                    let pair = apply(&mut self.arena, self.b_pair, &[self.inner, self.outer]);
                    apply(&mut self.arena, self.a_from_b, &[pair])
                } else {
                    // f(p,q) = A.first(p,q).
                    apply(&mut self.arena, self.a_first, &[self.outer, self.inner])
                };
                let f = lambda(&mut self.arena, &[self.two, self.two], body);
                let value = apply(&mut self.arena, self.b_branch, &[f]);
                let pair = apply(&mut self.arena, self.fold_b, &[value]);
                self.arena.insert(if first {
                    Term::Fst { pair }
                } else {
                    Term::Snd { pair }
                })
            }
        }
    }

    fn equation(mut self, case: Case, rhs: bool) -> (TermArena, MathematicalCertificate) {
        let lhs = self.expression(case);
        let literal = if rhs { self.one } else { self.zero };
        let expected = self.arena.insert(Term::Id {
            ty: self.two,
            left: lhs,
            right: literal,
        });
        // The submitted proof is reflexivity on the literal. It contains no recursive calculations.
        let witness = self.arena.insert(Term::Refl {
            ty: self.two,
            value: literal,
        });
        (
            self.arena,
            MathematicalCertificate::with_signature(self.signature, vec![], witness, expected),
        )
    }
}

#[derive(Copy, Clone, Debug)]
enum Case {
    First,
    Second,
    FromB,
    Function { nested: bool, first: bool },
    Select { second: bool },
    WrongTargetA,
    WrongTargetB,
}

fn payload(case: Case, rhs: bool) -> ProofTerm {
    let (arena, certificate) = Fixture::new().equation(case, rhs);
    ProofTerm::Mathematical {
        type_identity: "MutualFoldEquation".into(),
        certificate: encode_mathematical_certificate(&arena, &certificate).unwrap(),
    }
}
fn key(case: Case, rhs: bool) -> Vec<u8> {
    // The caller builds its equation before inspecting the supplied proof bytes.
    let mut requested = Fixture::new();
    let expression = requested.expression(case);
    let demanded = requested.arena.insert(Term::Id {
        ty: requested.two,
        left: expression,
        right: if rhs { requested.one } else { requested.zero },
    });
    let carrier =
        MathematicalCertificate::with_signature(requested.signature, vec![], demanded, demanded);
    mathematical_carrier_key(&requested.arena, &carrier).unwrap()
}
fn computed(case: Case) -> bool {
    let mut f = Fixture::new();
    let expression = f.expression(case);
    let signature = check_signature(&mut f.arena, &f.signature, &mut Budget::default()).unwrap();
    let h =
        weak_head_normalize(&mut f.arena, &signature, expression, &mut Budget::default()).unwrap();
    match f.arena.get(h) {
        Term::TwoZero => false,
        Term::TwoOne => true,
        t => panic!("{case:?} returned {t:?}"),
    }
}
#[expect(
    clippy::result_large_err,
    reason = "the public receiver fixes the error type"
)]
fn receive(submitted: &ProofTerm, expected: &[u8]) -> Result<(), Error> {
    verify_mathematical_proof_actual(
        submitted,
        "MutualFoldEquation",
        expected,
        &BTreeSet::new(),
        &mut Budget::default(),
    )
}

fn main() {
    indexed::check();
    for (case, rhs) in [
        (Case::First, false),
        (Case::Second, true),
        (Case::FromB, true),
        (Case::Select { second: false }, false),
        (Case::Select { second: true }, true),
        (
            Case::Function {
                nested: false,
                first: true,
            },
            false,
        ),
        (
            Case::Function {
                nested: false,
                first: false,
            },
            true,
        ),
        (
            Case::Function {
                nested: true,
                first: true,
            },
            true,
        ),
        (
            Case::Function {
                nested: true,
                first: false,
            },
            false,
        ),
    ] {
        assert_eq!(computed(case), rhs, "{case:?} computed value");
        let good = payload(case, rhs);
        let bad = payload(case, !rhs);
        let good_key = key(case, rhs);
        let bad_key = key(case, !rhs);
        assert_ne!(good_key, bad_key);
        receive(&good, &good_key).unwrap_or_else(|e| panic!("{case:?} = {rhs}: {e:?}"));
        let incorrect = receive(&bad, &bad_key);
        assert!(
            matches!(
                incorrect,
                Err(Error::Kernel(CoreError::TypeMismatch { .. }))
            ),
            "{case:?} wrong equation: {incorrect:?}"
        );
        assert!(matches!(
            receive(&good, &bad_key),
            Err(Error::KernelCarrierMismatch)
        ));
        println!(
            "{case:?} = {rhs}: accepted; opposite equation Kernel(TypeMismatch); changed request KernelCarrierMismatch"
        );
    }
    for (case, demanded, supplied) in [(Case::WrongTargetA, 0, 1), (Case::WrongTargetB, 1, 0)] {
        let proof = payload(case, false);
        let bad = receive(&proof, &key(case, false));
        assert!(
            matches!(
                bad,
                Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
            ),
            "{case:?}: {bad:?}"
        );
        // Replay in an owned arena so both handles in the diagnostic can be inspected.
        let ProofTerm::Mathematical { certificate, .. } = proof else {
            unreachable!()
        };
        let mut d = decode_mathematical_certificate(&certificate).unwrap();
        let err =
            verify_mathematical_certificate(&mut d.arena, &d.certificate, &mut Budget::default())
                .unwrap_err();
        let CoreError::ArgumentTypeMismatch { expected, actual } = err else {
            panic!("{case:?}: {err:?}");
        };
        for (h, index) in [(expected, demanded), (actual, supplied)] {
            assert!(
                matches!(d.arena.get(h),Term::Constant{declaration,levels} if declaration==index && levels.is_empty())
            );
        }
        println!(
            "{case:?}: Kernel(ArgumentTypeMismatch), expected mutual member {demanded}, actual {supplied}"
        );
    }
}
