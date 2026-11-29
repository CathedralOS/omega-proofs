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

// h consumes F(λx. f x) and returns F(f). Both application sites in
// h(h(p)) need eta comparison before the final requested type is checked.
fn nested_signature(arena: &mut TermArena, t: &Types) -> Vec<Declaration> {
    let mut rows = signature(arena, t, 1, false);
    let family = name(arena, 3);
    let g = name(arena, 2);
    let different = arena.insert(Term::Apply {
        function: family,
        argument: g,
    });
    let expanded = name(arena, 5);
    let direct = rows[4].ty;
    let consumer = arena.insert(Term::Pi {
        domain: expanded,
        codomain: direct,
    });
    rows.push(Declaration::assumption(0, different));
    rows.push(Declaration::assumption(0, consumer));
    rows.push(Declaration::definition(0, t.sort, direct));
    rows
}

fn nested_applications() {
    for (witness, grants) in [(4, &[0, 1, 3, 4, 7][..]), (6, &[0, 1, 2, 3, 6, 7][..])] {
        let proof = Submission::build(
            0,
            nested_signature,
            |arena, _| {
                let function = name(arena, 7);
                let argument = name(arena, witness);
                let inner = arena.insert(Term::Apply { function, argument });
                arena.insert(Term::Apply {
                    function,
                    argument: inner,
                })
            },
            Goal::Declaration(8),
            grants,
        );
        let result = proof.verify(grants);
        if witness == 4 {
            result.unwrap();
        } else {
            assert!(matches!(
                result,
                Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
            ));
        }
    }
    println!(
        "Nested applications: both eta conversions passed and the distinct function failed at its argument."
    );
}

// H(p) is a type only after the checker compares p's function index by eta.
fn annotated_family(arena: &mut TermArena, witness: u32) -> mathematical_kernel::TermHandle {
    let function = name(arena, 7);
    let argument = name(arena, witness);
    arena.insert(Term::Apply { function, argument })
}

fn binder_signature(arena: &mut TermArena, t: &Types) -> Vec<Declaration> {
    let mut rows = signature(arena, t, 1, false);
    let family = name(arena, 3);
    let g = name(arena, 2);
    let other = arena.insert(Term::Apply {
        function: family,
        argument: g,
    });
    rows.push(Declaration::assumption(0, other));
    let expanded = name(arena, 5);
    let builder = arena.insert(Term::Pi {
        domain: expanded,
        codomain: t.sort,
    });
    rows.push(Declaration::assumption(0, builder));
    let annotation = annotated_family(arena, 4);
    let arrow = arena.insert(Term::Pi {
        domain: annotation,
        codomain: annotation,
    });
    rows.push(Declaration::definition(0, t.sort, arrow));
    rows
}

fn binder_annotations() {
    for (witness, grants) in [(4, &[0, 1, 3, 4, 7][..]), (6, &[0, 1, 2, 3, 4, 6, 7][..])] {
        let proof = Submission::build(
            0,
            binder_signature,
            |arena, t| {
                let domain = annotated_family(arena, witness);
                arena.insert(Term::Lambda {
                    domain,
                    body: t.parameter,
                })
            },
            Goal::Declaration(8),
            grants,
        );
        let result = proof.verify(grants);
        if witness == 4 {
            result.unwrap();
        } else {
            assert!(
                matches!(
                    result,
                    Err(Error::Kernel(CoreError::ArgumentTypeMismatch { .. }))
                ),
                "{result:?}"
            );
        }
    }
    println!("Binder annotations: the eta-indexed type passed and the wrong argument was refused.");
}

pub(super) fn check() {
    binder_annotations();
    nested_applications();
    for reverse in [false, true] {
        let good = Submission::build(
            0,
            |a, t| signature(a, t, 1, reverse),
            |arena, _| name(arena, 4),
            Goal::Declaration(5),
            &[0, 1, 3, 4],
        );
        good.verify(&[0, 1, 3, 4]).unwrap();
        assert!(
            matches!(good.verify(&[0, 2, 3, 4]), Err(Error::UngrantedAssumptions(ref missing))
            if missing == &BTreeSet::from([1]))
        );
        let changed = Submission::build(
            0,
            |a, t| signature(a, t, 2, reverse),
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
