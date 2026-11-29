// The observer reads the same bytes as the public decoder. The Boolean fixture
// is a valid kernel receipt outside the ordinary Lean fragment.
use mathematical_kernel::{
    Budget, Declaration, DeclarationKind, Level, MathematicalCertificate, Sort, Term, TermArena,
    TermHandle, verify_mathematical_certificate,
};
use terminal_codec::{decode_mathematical_certificate, encode_mathematical_certificate};

fn emit(label: &str, arena: &TermArena, certificate: &MathematicalCertificate, check: bool) {
    let bytes = encode_mathematical_certificate(arena, certificate).unwrap();
    let mut parsed = decode_mathematical_certificate(&bytes).unwrap();
    if check {
        verify_mathematical_certificate(
            &mut parsed.arena,
            &parsed.certificate,
            &mut Budget::default(),
        )
        .unwrap();
    }
    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    println!("ordinary-wire {label} {hex}");
}

fn name(arena: &mut TermArena, declaration: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: vec![],
    })
}

fn main() {
    let mut arena = TermArena::new();
    let u = arena.insert(Term::Sort(Sort::Type(Level::Constant(258))));
    let bound = arena.insert(Term::Variable(0));
    let bottom = arena.insert(Term::Pi {
        domain: u,
        codomain: bound,
    });
    let term = name(&mut arena, 0);
    let discarded = name(&mut arena, 1);
    let expected = name(&mut arena, 2);
    let lambda = arena.insert(Term::Lambda {
        domain: bottom,
        body: bottom,
    });
    let call = arena.insert(Term::Apply {
        function: lambda,
        argument: discarded,
    });
    let ty = arena.insert(Term::Sort(Sort::Type(Level::Constant(259))));
    let declarations = vec![
        Declaration::assumption(0, bottom),
        Declaration::assumption(0, bottom),
        Declaration::definition(0, ty, call),
    ];
    let receipt = MathematicalCertificate::with_signature(declarations, vec![], term, expected);
    emit("alias", &arena, &receipt, true);
    let b = arena.insert(Term::Two);
    let one = arena.insert(Term::TwoOne);
    emit(
        "boolean",
        &arena,
        &MathematicalCertificate::closed(vec![], one, b),
        true,
    );
    let mut changed = receipt.clone();
    changed.level_arity = 1;
    emit("certificate_arity", &arena, &changed, false);
    let mut changed = receipt.clone();
    changed.context.push(bottom);
    emit("open_context", &arena, &changed, false);
    let mut changed = receipt.clone();
    changed.signature[0].level_arity = 1;
    emit("declaration_arity", &arena, &changed, false);
    for (label, kind) in [
        (
            "inductive",
            DeclarationKind::Inductive {
                num_mutual: 1,
                mutual_index: 0,
                num_params: 0,
                num_constructors: 0,
            },
        ),
        (
            "constructor",
            DeclarationKind::Constructor {
                inductive: 0,
                constructor_index: 0,
            },
        ),
        ("recursor", DeclarationKind::Recursor { inductive: 0 }),
    ] {
        let mut changed = receipt.clone();
        changed.signature[0].kind = kind;
        emit(label, &arena, &changed, false);
    }
    for (label, other) in [
        (
            "level_instance",
            Term::Constant {
                declaration: 1,
                levels: vec![Level::Constant(258)],
            },
        ),
        (
            "strict_sort",
            Term::Sort(Sort::Strict(Level::Constant(258))),
        ),
        (
            "level_parameter",
            Term::Sort(Sort::Type(Level::Parameter(0))),
        ),
        ("unbound", Term::Variable(0)),
    ] {
        let mut changed = receipt.clone();
        changed.term = arena.insert(other);
        emit(label, &arena, &changed, false);
    }
}
