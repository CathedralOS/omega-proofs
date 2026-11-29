use super::{Error, Goal, Submission, Types, name};
use mathematical_kernel::{CoreError, Declaration, Term, TermArena};
use std::collections::BTreeSet;

// The witness has type F(f). Its requested type is named by row 5, whose
// definition applies F to an eta expansion. Row 2 is a distinct function
// of the same type as f.
fn signature(arena: &mut TermArena, t: &Types, function: u32, reverse: bool) -> Vec<Declaration> {
    let carrier = name(arena, 0);
    let arrow = arena.insert(Term::Pi {
        domain: carrier,
        codomain: carrier,
    });
    let family_type = arena.insert(Term::Pi {
        domain: arrow,
        codomain: t.sort,
    });
    let family = name(arena, 3);
    let f = name(arena, 1);
    let direct = arena.insert(Term::Apply {
        function: family,
        argument: f,
    });
    let named = name(arena, function);
    let bound = arena.insert(Term::Variable(0));
    let application = arena.insert(Term::Apply {
        function: named,
        argument: bound,
    });
    let expansion = arena.insert(Term::Lambda {
        domain: carrier,
        body: application,
    });
    let expanded = arena.insert(Term::Apply {
        function: family,
        argument: expansion,
    });
    let (inferred, expected) = if reverse {
        (expanded, direct)
    } else {
        (direct, expanded)
    };
    vec![
        Declaration::assumption(0, t.sort),
        Declaration::assumption(0, arrow),
        Declaration::assumption(0, arrow),
        Declaration::assumption(0, family_type),
        Declaration::assumption(0, inferred),
        Declaration::definition(0, t.sort, expected),
    ]
}

pub(super) fn check() {
    for reverse in [false, true] {
        let good = Submission::build(
            0,
            if reverse {
                |a, t| signature(a, t, 1, true)
            } else {
                |a, t| signature(a, t, 1, false)
            },
            |arena, _| name(arena, 4),
            Goal::Declaration(5),
            &[0, 1, 3, 4],
        );
        good.verify(&[0, 1, 3, 4]).unwrap();
        assert!(
            matches!(good.verify(&[0,2,3,4]), Err(Error::UngrantedAssumptions(ref missing))
            if missing == &BTreeSet::from([1]))
        );
        let changed = Submission::build(
            0,
            if reverse {
                |a, t| signature(a, t, 2, true)
            } else {
                |a, t| signature(a, t, 2, false)
            },
            |arena, _| name(arena, 4),
            Goal::Declaration(5),
            &[0, 1, 2, 3, 4],
        );
        assert!(matches!(
            changed.verify(&[0, 1, 2, 3, 4]),
            Err(Error::Kernel(CoreError::TypeMismatch { .. }))
        ));
    }
    println!("Granted type families: both eta directions and both controls matched.");
}
