use mathematical_kernel::{
    Declaration, Level, MathematicalCertificate, Sort, Term, TermArena, TermHandle,
};
use terminal_codec::{decode_mathematical_certificate, encode_mathematical_certificate};

#[derive(Debug, PartialEq)]
enum Tree {
    Variable(u32),
    Sort(Sort),
    Constant(u32, Vec<Level>),
    Pair(Box<Tree>, Box<Tree>),
}

fn unfold(arena: &TermArena, root: TermHandle) -> Tree {
    match arena.get(root) {
        Term::Variable(i) => Tree::Variable(i),
        Term::Sort(s) => Tree::Sort(s),
        Term::Constant {
            declaration,
            levels,
        } => Tree::Constant(declaration, levels),
        Term::Pair { first, second } => Tree::Pair(
            Box::new(unfold(arena, first)),
            Box::new(unfold(arena, second)),
        ),
        term => panic!("unexpected test term {term:?}"),
    }
}

fn roots(c: &MathematicalCertificate) -> Vec<TermHandle> {
    let mut selected = Vec::new();
    for d in &c.signature {
        selected.push(d.ty);
        selected.extend(d.body);
    }
    selected.extend(c.context.iter().copied());
    selected.extend([c.term, c.expected]);
    selected
}

fn check(shared: bool, reversed: bool, padding: usize) -> Vec<u8> {
    let mut arena = TermArena::new();
    for i in 0..padding {
        arena.insert(Term::Variable(500 + i as u32));
    }
    let strict = Sort::Strict(Level::Maximum(
        Box::new(Level::Parameter(1)),
        Box::new(Level::Constant(4)),
    ));
    let call = Term::Constant {
        declaration: 2,
        levels: vec![Level::Constant(3), Level::Parameter(0)],
    };
    let (a, b) = if reversed {
        let b = arena.insert(call);
        (arena.insert(Term::Sort(strict)), b)
    } else {
        (arena.insert(Term::Sort(strict)), arena.insert(call))
    };
    let repeat = if shared {
        a
    } else {
        arena.insert(arena.get(a))
    };
    let p = arena.insert(Term::Pair {
        first: a,
        second: b,
    });
    let q = if shared {
        p
    } else {
        arena.insert(Term::Pair {
            first: repeat,
            second: b,
        })
    };
    let root = arena.insert(Term::Pair {
        first: p,
        second: q,
    });
    let variable = arena.insert(Term::Variable(31));
    let cert = MathematicalCertificate::with_signature(
        vec![
            Declaration::definition(2, variable, root),
            Declaration::assumption(1, repeat),
        ],
        vec![b, p, repeat, b],
        q,
        root,
    );
    let selected = roots(&cert)
        .into_iter()
        .map(|h| unfold(&arena, h))
        .collect::<Vec<_>>();
    let bytes = encode_mathematical_certificate(&arena, &cert).unwrap();
    let d = decode_mathematical_certificate(&bytes).unwrap();
    let recovered = roots(&d.certificate)
        .into_iter()
        .map(|h| unfold(&d.arena, h))
        .collect::<Vec<_>>();
    assert_eq!(selected, recovered);
    let Term::Pair { first, second } = d.arena.get(d.certificate.expected) else {
        panic!("expected a pair")
    };
    assert_eq!(first, second);
    assert_eq!(first, d.certificate.term);
    assert_eq!(d.certificate.context[0], d.certificate.context[3]);
    assert_eq!(u32::from_le_bytes(bytes[14..18].try_into().unwrap()), 5);
    bytes
}

fn main() {
    let baseline = check(true, false, 0);
    for shared in [false, true] {
        for reversed in [false, true] {
            for padding in [0, 3, 17] {
                assert_eq!(check(shared, reversed, padding), baseline);
            }
        }
    }
    let mut bad = baseline;
    let start = bad.len() - 4;
    bad[start..].copy_from_slice(&u32::MAX.to_le_bytes());
    match decode_mathematical_certificate(&bad) {
        Err(e) => assert!(
            e.to_string().contains("root index outside the term table"),
            "{e}"
        ),
        Ok(_) => panic!("accepted a root outside the term table"),
    }
    println!(
        "12 allocation and sharing variants preserved all 9 ordered roots in 5 distinct rows; the invalid root was refused"
    );
}
