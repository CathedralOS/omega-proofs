use mathematical_kernel::{Term, TermArena};

fn main() {
    let mut arena = TermArena::new();
    let zero = arena.insert(Term::Variable(0));
    let one = arena.insert(Term::Variable(1));
    let bound_and_free = arena.insert(Term::Pi {
        domain: zero,
        codomain: zero,
    });
    let lifted = arena.insert(Term::Pi {
        domain: one,
        codomain: zero,
    });
    let captured = arena.insert(Term::Pi {
        domain: one,
        codomain: one,
    });
    assert!(arena.structurally_equal_shifted(bound_and_free, lifted, 1));
    assert!(!arena.structurally_equal_shifted(bound_and_free, captured, 1));
    assert!(!arena.structurally_equal_shifted(bound_and_free, bound_and_free, 1));
    let duplicate = arena.insert(Term::Pi {
        domain: zero,
        codomain: zero,
    });
    assert!(arena.structurally_equal(bound_and_free, duplicate));
    assert!(!arena.structurally_equal(bound_and_free, lifted));

    let last = arena.insert(Term::Variable(u32::MAX));
    assert!(!arena.structurally_equal_shifted(last, zero, 1));
    assert!(arena.structurally_equal_shifted(last, last, 0));
    let near = arena.insert(Term::Variable(u32::MAX - 1));
    assert!(arena.structurally_equal_shifted(near, last, 1));

    println!("Shifted structural equality: 8 public comparisons matched.");
}
