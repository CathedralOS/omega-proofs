use mathematical_kernel::{Term, TermArena, TermHandle, shift, substitute};

// Put the only occurrence of variable zero in each field in turn. The
// expected result depends on whether that particular field binds it.
fn check_fields(
    name: &str,
    depths: &[u32],
    build: impl Fn(&mut std::iter::Copied<std::slice::Iter<'_, TermHandle>>) -> Term,
) {
    let mut arena = TermArena::new();
    let closed = arena.insert(Term::Two);
    let variable = arena.insert(Term::Variable(0));
    let argument = arena.insert(Term::TwoOne);
    for (position, &depth) in depths.iter().enumerate() {
        let mut children = vec![closed; depths.len()];
        children[position] = variable;
        let node = build(&mut children.iter().copied());
        let edges = node.bound_children().collect::<Vec<_>>();
        assert_eq!(
            edges,
            children
                .iter()
                .copied()
                .zip(depths.iter().copied())
                .collect::<Vec<_>>()
        );
        let term = arena.insert(node);
        let free = depth == 0;
        assert_eq!(
            arena.contains_free_variable(term, 0),
            free,
            "{name} field {position}"
        );
        let lifted = shift(&mut arena, term, 0, 1);
        let replaced = substitute(&mut arena, term, argument);
        for (i, &original) in children.iter().enumerate() {
            let shifted = arena.get(lifted).children().nth(i).unwrap();
            let sub = arena.get(replaced).children().nth(i).unwrap();
            if free && i == position {
                assert_eq!(arena.get(shifted), Term::Variable(1), "{name} field {i}");
                assert_eq!(sub, argument, "{name} field {i}");
            } else {
                assert_eq!(shifted, original, "{name} field {i}");
                assert_eq!(sub, original, "{name} field {i}");
            }
        }
    }
}

macro_rules! check {
    ($name:ident { $($field:ident: $depth:literal),+ }) => {
        check_fields(stringify!($name), &[$($depth),+], |children| Term::$name {
            $($field: children.next().unwrap()),+
        })
    };
}

fn main() {
    check!(Pi {
        domain: 0,
        codomain: 1
    });
    check!(Sigma {
        domain: 0,
        codomain: 1
    });
    check!(Lambda { domain: 0, body: 1 });
    check!(Apply {
        function: 0,
        argument: 0
    });
    check!(Pair {
        first: 0,
        second: 0
    });
    check!(Fst { pair: 0 });
    check!(Snd { pair: 0 });
    check!(CaseTwo {
        motive: 0,
        zero_branch: 0,
        one_branch: 0,
        scrutinee: 0
    });
    check!(Id {
        ty: 0,
        left: 0,
        right: 0
    });
    check!(Refl { ty: 0, value: 0 });
    check!(IdElim {
        motive: 0,
        base: 0,
        endpoint: 0,
        proof: 0
    });
    check!(EmptyElim {
        ty: 0,
        scrutinee: 0
    });
    check!(Squash { ty: 0 });
    check!(SquashIntro { ty: 0, value: 0 });
    check!(SquashElim {
        proposition: 0,
        function: 0,
        scrutinee: 0
    });
    check!(Box { ty: 0 });
    check!(BoxIntro { ty: 0, value: 0 });
    check!(BoxElim {
        motive: 0,
        body: 0,
        scrutinee: 0
    });
    // This index cannot be summarized as index + 1 in a u32.
    let mut arena = TermArena::new();
    let last = arena.insert(Term::Variable(u32::MAX));
    assert!(arena.contains_free_variable(last, u32::MAX));
    println!("Checked free variables, shift and substitution in every listed constructor field.");
}
