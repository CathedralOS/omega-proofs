use mathematical_kernel::{
    Budget, Context, CoreError, Level, MathematicalCertificate, Sort, Term, TermArena, TermHandle,
    check_type, convertible, infer_sort, infer_type, verify_mathematical_certificate,
    weak_head_normalize,
};
use semantic_vocabulary::ProofTerm;
use std::{collections::BTreeSet, env, fs, str::SplitWhitespace};
use terminal_wire::{
    MathematicalProofActualError as ReceiptError, decode_mathematical_certificate,
    encode_mathematical_certificate, mathematical_carrier_key, verify_mathematical_proof_actual,
};

struct Tokens<'a>(SplitWhitespace<'a>);

impl<'a> Tokens<'a> {
    fn take(&mut self) -> &'a str {
        self.0.next().expect("incomplete Lean row")
    }

    fn number(&mut self) -> u32 {
        self.take().parse().expect("unsigned 32-bit payload")
    }

    fn level(&mut self) -> Level {
        match self.take() {
            "l" => Level::Constant(self.number()),
            "p" => Level::Parameter(self.number()),
            "s" => Level::Successor(Box::new(self.level())),
            "m" => Level::Maximum(Box::new(self.level()), Box::new(self.level())),
            tag => panic!("unknown level {tag}"),
        }
    }

    fn term(&mut self, arena: &mut TermArena, depth: u32) -> TermHandle {
        let node = match self.take() {
            "v" => {
                let index = self.number();
                assert!(
                    index < depth,
                    "out-of-scope term variable {index} at {depth}"
                );
                Term::Variable(index)
            }
            "T" => Term::Sort(Sort::Type(self.level())),
            "S" => Term::Sort(Sort::Strict(self.level())),
            "P" => Term::Pi {
                domain: self.term(arena, depth),
                codomain: self.term(arena, depth + 1),
            },
            "G" => Term::Sigma {
                domain: self.term(arena, depth),
                codomain: self.term(arena, depth + 1),
            },
            "V" => Term::Pair {
                first: self.term(arena, depth),
                second: self.term(arena, depth),
            },
            "F" => Term::Fst { pair: self.term(arena, depth) },
            "R" => Term::Snd { pair: self.term(arena, depth) },
            "L" => Term::Lambda {
                domain: self.term(arena, depth),
                body: self.term(arena, depth + 1),
            },
            "A" => Term::Apply {
                function: self.term(arena, depth),
                argument: self.term(arena, depth),
            },
            tag => panic!("unknown term {tag}"),
        };
        arena.insert(node)
    }

    fn finish(&mut self) {
        assert_eq!(self.0.next(), None, "unconsumed operands");
    }
}

fn import(text: &str, arena: &mut TermArena, depth: u32) -> TermHandle {
    let mut tokens = Tokens(text.split_whitespace());
    let term = tokens.term(arena, depth);
    tokens.finish();
    term
}

fn show_level(l: &Level) -> String {
    match l {
        Level::Constant(i) => format!("l {i}"),
        Level::Parameter(i) => format!("p {i}"),
        Level::Successor(l) => format!("s {}", show_level(l)),
        Level::Maximum(l, r) => format!("m {} {}", show_level(l), show_level(r)),
    }
}

fn show(arena: &TermArena, t: TermHandle) -> String {
    let child = |h| show(arena, h);
    match arena.get(t) {
        Term::Sort(Sort::Type(l)) => format!("T {}", show_level(&l)),
        Term::Sort(Sort::Strict(l)) => format!("S {}", show_level(&l)),
        Term::Variable(i) => format!("v {i}"),
        Term::Pi { domain, codomain } => format!("P {} {}", child(domain), child(codomain)),
        Term::Sigma { domain, codomain } => format!("G {} {}", child(domain), child(codomain)),
        Term::Pair { first, second } => format!("V {} {}", child(first), child(second)),
        Term::Fst { pair } => format!("F {}", child(pair)),
        Term::Snd { pair } => format!("R {}", child(pair)),
        Term::Lambda { domain, body } => format!("L {} {}", child(domain), child(body)),
        Term::Apply { function, argument } => {
            format!("A {} {}", child(function), child(argument))
        }
        other => panic!("term outside common fragment: {other:?}"),
    }
}

fn import_context(arena: &mut TermArena, arity: &str, context: &str) -> (Context, u32) {
    let mut ctx = Context::with_level_arity(arity.parse().expect("universe arity"));
    let mut depth = 0;
    for text in context.split('|').filter(|text| !text.is_empty()) {
        let domain = import(text, arena, depth);
        assert_eq!(show(arena, domain), text);
        infer_sort(arena, &ctx, domain, &mut Budget::default()).expect("sorted prefix");
        ctx = ctx.extend(domain);
        depth += 1;
    }
    (ctx, depth)
}

fn compare([name, arity, context, subject, expected]: [&str; 5]) {
    let mut arena = TermArena::new();
    let (ctx, depth) = import_context(&mut arena, arity, context);
    let term = import(subject, &mut arena, depth);
    assert_eq!(show(&arena, term), subject);
    let actual = match infer_type(&mut arena, &ctx, term, &mut Budget::default()) {
        Ok(ty) => format!("ok {}", show(&arena, ty)),
        Err(CoreError::ArgumentTypeMismatch { expected, actual }) => format!(
            "argument {} {}",
            show(&arena, expected),
            show(&arena, actual)
        ),
        Err(CoreError::NotAFunction {
            function,
            actual_type,
        }) => {
            let Term::Apply {
                function: original, ..
            } = arena.get(term)
            else {
                panic!("not application")
            };
            assert!(arena.structurally_equal(function, original));
            format!("nonfunction {}", show(&arena, actual_type))
        }
        Err(CoreError::UnboundLevelParameter {
            index,
            arity: reported,
        }) => {
            assert_eq!(reported.to_string(), arity);
            format!("level {index}")
        }
        other => panic!("{name}: unexpected {other:?}"),
    };
    assert_eq!(actual, expected, "{name}: Lean result differs from Rust");
    println!("{name}\t{actual}");
}

fn compare_certificate([name, request, attached, witness, expected]: [&str; 5]) {
    let mut caller = TermArena::new();
    let goal = import(request, &mut caller, 0);
    assert_eq!(show(&caller, goal), request);
    let wanted = MathematicalCertificate::with_signature(vec![], vec![], goal, goal);
    let key = mathematical_carrier_key(&caller, &wanted).unwrap();

    let mut source = TermArena::new();
    let term = import(witness, &mut source, 0);
    let ty = import(attached, &mut source, 0);
    assert_eq!(show(&source, term), witness);
    assert_eq!(show(&source, ty), attached);
    if matches!(name, "cert-bad-annotation" | "cert-valid-annotation") {
        let Term::Lambda { domain: ann, .. } = source.get(term) else {
            panic!("expected lambda")
        };
        let Term::Pi { domain, .. } = source.get(ty) else {
            panic!("expected Pi")
        };
        let reduced = weak_head_normalize(
            &mut source,
            Context::empty().signature(),
            ann,
            &mut Budget::default(),
        )
        .unwrap();
        assert!(source.structurally_equal(reduced, domain));
    }
    let cert = MathematicalCertificate::with_signature(vec![], vec![], term, ty);
    let payload = ProofTerm::Mathematical {
        type_identity: "FormationComparison".into(),
        certificate: encode_mathematical_certificate(&source, &cert).unwrap(),
    };
    let verdict = verify_mathematical_proof_actual(
        &payload,
        "FormationComparison",
        &key,
        &BTreeSet::new(),
        &mut Budget::default(),
    );
    let actual = match verdict {
        Ok(()) => "accepted".to_string(),
        Err(ReceiptError::KernelCarrierMismatch) => "carrier".to_string(),
        Err(ReceiptError::Kernel(error)) => {
            // The receiver owns its temporary decoded arena. Replaying the same
            // bytes in the public kernel gives us the error operands in their own arena.
            let ProofTerm::Mathematical { certificate, .. } = &payload else {
                unreachable!()
            };
            let mut decoded = decode_mathematical_certificate(certificate).unwrap();
            let inner = verify_mathematical_certificate(
                &mut decoded.arena,
                &decoded.certificate,
                &mut Budget::default(),
            )
            .unwrap_err();
            let (class, wanted, got) = match (error, inner) {
                (CoreError::TypeMismatch { .. }, CoreError::TypeMismatch { expected, actual }) => {
                    ("type", expected, actual)
                }
                (
                    CoreError::ArgumentTypeMismatch { .. },
                    CoreError::ArgumentTypeMismatch { expected, actual },
                ) => ("argument", expected, actual),
                pair => panic!("{name}: unexpected receiver and replay diagnostics {pair:?}"),
            };
            format!(
                "{class} {} {}",
                show(&decoded.arena, wanted),
                show(&decoded.arena, got)
            )
        }
        other => panic!("{name}: unexpected receipt {other:?}"),
    };
    assert_eq!(actual, expected, "{name}: closed certificate differs");
    println!("{name}\t{actual}");
}

fn check_fiber_operands(
    arena: &mut TermArena,
    ctx: &Context,
    left: TermHandle,
    right: TermHandle,
    shared: TermHandle,
    strict: bool,
) {
    let [(x, fp), (y, fq)] = [left, right].map(|node| {
        let Term::Apply { function, argument } = arena.get(node) else {
            panic!("expected nested application")
        };
        let complete = infer_type(arena, ctx, node, &mut Budget::default()).unwrap();
        assert!(arena.structurally_equal(complete, shared));
        let ft = infer_type(arena, ctx, function, &mut Budget::default()).unwrap();
        let Term::Pi { domain, .. } = arena.get(ft) else {
            panic!("expected inferred Pi")
        };
        let actual = infer_type(arena, ctx, argument, &mut Budget::default()).unwrap();
        assert!(arena.structurally_equal(actual, domain));
        assert_eq!(
            infer_sort(arena, ctx, domain, &mut Budget::default())
                .unwrap()
                .is_strict(),
            strict
        );
        (argument, domain)
    });
    assert!(!arena.structurally_equal(fp, fq));
    let universe = arena.insert(Term::Sort(if strict {
        Sort::Strict(Level::Constant(0))
    } else {
        Sort::Type(Level::Constant(0))
    }));
    assert_eq!(
        convertible(arena, ctx, fp, fq, universe, &mut Budget::default()),
        Ok(true)
    );
    for domain in [fp, fq] {
        for value in [x, y] {
            check_type(arena, ctx, value, domain, &mut Budget::default()).unwrap();
        }
        assert_eq!(
            convertible(arena, ctx, x, y, domain, &mut Budget::default()),
            Ok(strict)
        );
    }
    assert_eq!(
        convertible(arena, ctx, right, left, shared, &mut Budget::default()),
        Ok(strict)
    );
}

// In ((h K) r) x, inference gives the head the raw type K r. Its
// normalization must recover the domain G r from that particular K.
fn check_specialized_head(
    arena: &mut TermArena,
    ctx: &Context,
    node: TermHandle,
    shared: TermHandle,
) {
    let Term::Apply { function: head, .. } = arena.get(node) else {
        panic!("expected full application")
    };
    let Term::Apply {
        function: initial,
        argument: proof,
    } = arena.get(head)
    else {
        panic!("expected specialized head")
    };
    let Term::Apply {
        argument: family, ..
    } = arena.get(initial)
    else {
        panic!("expected family selection")
    };
    let inferred = infer_type(arena, ctx, node, &mut Budget::default()).unwrap();
    assert!(arena.structurally_equal(inferred, shared));
    let raw = infer_type(arena, ctx, head, &mut Budget::default()).unwrap();
    let expected = arena.insert(Term::Apply {
        function: family,
        argument: proof,
    });
    assert!(arena.structurally_equal(raw, expected));
    let exposed = weak_head_normalize(arena, ctx.signature(), raw, &mut Budget::default()).unwrap();
    let Term::Pi { domain, codomain } = arena.get(exposed) else {
        panic!("expected specialized Pi")
    };
    let g = arena.insert(Term::Variable(5));
    let requested = arena.insert(Term::Apply {
        function: g,
        argument: proof,
    });
    assert!(arena.structurally_equal(domain, requested));
    assert!(arena.structurally_equal(codomain, shared));
}

enum ArrowDomain {
    Variable,
    Beta,
    Indexed,
}

// The two outer functions select different proofs. Check the arrow inferred
// for each supplied argument, including the shift of its codomain under z.
fn check_distinct_arrows(
    arena: &mut TermArena,
    ctx: &Context,
    left: TermHandle,
    right: TermHandle,
    universe: TermHandle,
    expected_domain: ArrowDomain,
) {
    let [lt, rt] = [left, right].map(|node| {
        let Term::Apply {
            function: head,
            argument,
        } = arena.get(node)
        else {
            panic!("expected application")
        };
        let Term::Apply {
            argument: proof, ..
        } = arena.get(head)
        else {
            panic!("expected indexed function")
        };
        let Term::Variable(index) = arena.get(proof) else {
            panic!("expected proof variable")
        };
        let inferred = infer_type(arena, ctx, argument, &mut Budget::default()).unwrap();
        let Term::Pi { domain, codomain } = arena.get(inferred) else {
            panic!("expected function operand")
        };
        match expected_domain {
            ArrowDomain::Beta => {
                assert_eq!(show(arena, domain), format!("A L v 7 v 5 v {index}"));
                let reduced =
                    weak_head_normalize(arena, ctx.signature(), domain, &mut Budget::default())
                        .unwrap();
                assert!(matches!(arena.get(reduced), Term::Variable(4)));
            }
            ArrowDomain::Indexed => assert_eq!(show(arena, domain), format!("A v 4 v {index}")),
            ArrowDomain::Variable => assert!(matches!(arena.get(domain), Term::Variable(4))),
        }
        let Term::Apply {
            function: family,
            argument: lifted,
        } = arena.get(codomain)
        else {
            panic!("expected indexed codomain")
        };
        assert!(matches!(arena.get(family), Term::Variable(4)));
        assert!(matches!(arena.get(lifted),Term::Variable(i) if i == index+1));
        inferred
    });
    assert!(!arena.structurally_equal(lt, rt));
    assert_eq!(
        convertible(arena, ctx, lt, rt, universe, &mut Budget::default()),
        Ok(true)
    );
}

fn compare_conversion([name, arity, context, lhs, rhs, shared, expected]: [&str; 7]) {
    let mut arena = TermArena::new();
    let (ctx, depth) = import_context(&mut arena, arity, context);
    let [left, right, ty] = [lhs, rhs, shared].map(|text| {
        let node = import(text, &mut arena, depth);
        assert_eq!(show(&arena, node), text);
        node
    });
    if name.starts_with("eta-neutral-") {
        let [lhs_head, rhs_head] = [left, right].map(|node| {
            let inferred = infer_type(&mut arena, &ctx, node, &mut Budget::default()).unwrap();
            assert!(arena.structurally_equal(inferred, ty));
            let Term::Apply { function, .. } = arena.get(node) else {
                panic!("expected application")
            };
            assert!(matches!(arena.get(function), Term::Apply { .. }));
            function
        });
        assert!(!arena.structurally_equal(lhs_head, rhs_head));
        let [lt, rt] = [lhs_head, rhs_head]
            .map(|t| infer_type(&mut arena, &ctx, t, &mut Budget::default()).unwrap());
        assert_eq!(
            arena.structurally_equal(lt, rt),
            name != "eta-neutral-dependent"
        );
    }
    if name.starts_with("cross-fiber-") {
        check_fiber_operands(
            &mut arena,
            &ctx,
            left,
            right,
            ty,
            name == "cross-fiber-strict",
        );
    }
    if name.starts_with("eta-specialized-") {
        check_specialized_head(&mut arena, &ctx, left, ty);
        check_specialized_head(&mut arena, &ctx, right, ty);
    }
    let arrow_domain = if name.starts_with("eta-beta-domains") {
        Some(ArrowDomain::Beta)
    } else if name.starts_with("eta-dual-fiber") {
        Some(ArrowDomain::Indexed)
    } else if name.starts_with("eta-distinct-domains") {
        Some(ArrowDomain::Variable)
    } else {
        None
    };
    if let Some(domain) = arrow_domain {
        check_distinct_arrows(&mut arena, &ctx, left, right, ty, domain);
    }
    let actual = match convertible(&mut arena, &ctx, left, right, ty, &mut Budget::default()) {
        Ok(true) => "equal".to_owned(),
        Ok(false) => "different".to_owned(),
        Err(CoreError::TypeMismatch { expected, actual }) => format!(
            "ill-typed {} {}",
            show(&arena, expected),
            show(&arena, actual)
        ),
        other => panic!("{name}: unexpected public conversion result {other:?}"),
    };
    assert_eq!(actual, expected, "{name}: public conversion differs");
    println!("{name}\t{actual}");
}

fn main() {
    let path = env::args_os().nth(1).expect("Lean observation file");
    let source = fs::read_to_string(path).unwrap();
    for row in source.lines() {
        let fields: Vec<_> = row.split('\t').collect();
        if fields[0].starts_with("eta-")
            || fields[0].starts_with("cross-fiber-")
            || fields[0].starts_with("unrelated-")
            || fields[0].starts_with("pair-")
        {
            compare_conversion(fields.try_into().expect("seven conversion fields"));
        } else {
            let fields: [&str; 5] = fields.try_into().expect("five fields");
            if fields[0].starts_with("cert-") {
                compare_certificate(fields);
            } else {
                compare(fields);
            }
        }
    }
}
