use mathematical_kernel::{
    Budget, CoreError, Level, Sort, Term, TermArena, TermHandle as H, check_signature,
    declare_inductive_family, weak_head_normalize_retaining,
};

fn app(a: &mut TermArena, f: H, x: H) -> H {
    a.insert(Term::Apply {
        function: f,
        argument: x,
    })
}
fn apply(a: &mut TermArena, f: H, xs: &[H]) -> H {
    xs.iter().fold(f, |head, &x| app(a, head, x))
}
fn global(a: &mut TermArena, declaration: u32, levels: Vec<Level>) -> H {
    a.insert(Term::Constant {
        declaration,
        levels,
    })
}
fn id_app(a: &mut TermArena, sort: H, x: H) -> H {
    let body = a.insert(Term::Variable(0));
    let id = a.insert(Term::Lambda { domain: sort, body });
    app(a, id, x)
}
fn main() {
    let mut a = TermArena::new();
    let sort = a.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let nat = global(&mut a, 0, vec![]);
    let succ_type = a.insert(Term::Pi {
        domain: nat,
        codomain: nat,
    });
    let mut decls = declare_inductive_family(&mut a, 0, 0, 0, sort, &[nat, succ_type]);
    let foreign = global(&mut a, 4, vec![]);
    decls.extend(declare_inductive_family(&mut a, 4, 0, 0, sort, &[foreign]));
    let sig = check_signature(&mut a, &decls, &mut Budget::default()).unwrap();
    let rec = global(&mut a, 3, vec![Level::Constant(0)]);
    let zero = global(&mut a, 1, vec![]);
    let succ = global(&mut a, 2, vec![]);
    let major = app(&mut a, succ, zero);
    let motive = a.insert(Term::Variable(7));
    let base = a.insert(Term::Variable(6));
    let step = a.insert(Term::Variable(5));
    let prefix = apply(&mut a, rec, &[motive, base, step]);
    let lhs = app(&mut a, prefix, major);
    let mut one = Budget::new(1);
    let direct = weak_head_normalize_retaining(&mut a, &sig, lhs, &mut one, &|_| false).unwrap();
    assert_eq!(one.remaining(), 0);
    let Term::Apply {
        function,
        argument: ih,
    } = a.get(direct)
    else {
        panic!("expected step applied to induction hypothesis")
    };
    assert_eq!(
        a.get(function),
        Term::Apply {
            function: step,
            argument: zero
        }
    );
    assert_eq!(
        a.get(ih),
        Term::Apply {
            function: prefix,
            argument: zero
        }
    );

    // The first application frame still points at a beta-redex after its head reduces.
    let indirect = id_app(&mut a, sort, rec);
    let old_prefix = apply(&mut a, indirect, &[motive, base, step]);
    let indirect = app(&mut a, old_prefix, major);
    let result =
        weak_head_normalize_retaining(&mut a, &sig, indirect, &mut Budget::new(2), &|_| false)
            .unwrap();
    assert!(a.structurally_equal(result, direct));
    let Term::Apply { argument: ih, .. } = a.get(result) else {
        panic!()
    };
    let Term::Apply {
        function: reused, ..
    } = a.get(ih)
    else {
        panic!()
    };
    assert_ne!(reused, old_prefix);

    let delayed = id_app(&mut a, sort, major);
    let delayed = app(&mut a, prefix, delayed);
    assert_eq!(
        weak_head_normalize_retaining(&mut a, &sig, delayed, &mut Budget::new(1), &|_| false),
        Err(CoreError::StepCeiling)
    );
    let delayed =
        weak_head_normalize_retaining(&mut a, &sig, delayed, &mut Budget::new(2), &|_| false)
            .unwrap();
    assert!(a.structurally_equal(delayed, direct));

    // Fst focuses slot zero like Apply, but it cannot supply a recursor operand.
    let blocked = a.insert(Term::Fst { pair: rec });
    let blocked = apply(&mut a, blocked, &[motive, base, step, major]);
    let projected = a.insert(Term::Fst { pair: lhs });
    let out =
        weak_head_normalize_retaining(&mut a, &sig, projected, &mut Budget::new(1), &|_| false)
            .unwrap();
    let Term::Fst { pair } = a.get(out) else {
        panic!("outer frame was lost")
    };
    assert!(a.structurally_equal(pair, direct));
    let other_ctor = global(&mut a, 5, vec![]);
    let wrong_family = app(&mut a, prefix, other_ctor);
    let wrong_arity = app(&mut a, prefix, succ);
    let wrong_levels = global(&mut a, 3, vec![]);
    let wrong_levels = apply(&mut a, wrong_levels, &[motive, base, step, major]);
    for stuck in [blocked, prefix, wrong_family, wrong_arity, wrong_levels] {
        let out =
            weak_head_normalize_retaining(&mut a, &sig, stuck, &mut Budget::new(0), &|_| false)
                .unwrap();
        assert!(a.structurally_equal(stuck, out));
    }
    let retained =
        weak_head_normalize_retaining(&mut a, &sig, lhs, &mut Budget::new(0), &|d| d == 3).unwrap();
    assert!(a.structurally_equal(lhs, retained));
    println!(
        "checked exact reused and rebuilt prefixes, normalized major budget, inner and outer projections, wrong family, arities, and retained head"
    );
}
