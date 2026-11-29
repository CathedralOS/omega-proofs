use arena::Arena;
use mathematical_kernel::{Budget, Context, Level, Sort, Term, TermArena, TermHandle, infer_type};
use mathematical_kernel::{
    CoreError, Declaration, DeclarationKind, MathematicalCertificate,
    certificate_assumption_closure, check_signature, check_signature_with_attribution,
    verify_mathematical_certificate,
};

include!("ordinary_row.rs");
include!("binder_writes.rs");

fn key(handle: TermHandle) -> String {
    format!("{} {}", handle.arena_index(), handle.generation())
}

fn row(handle: TermHandle, term: &Term) {
    let fields = match ordinary_row(term).expect("expected an ordinary represented row") {
        PhysicalRow::Variable(i) => format!("var {i}"),
        PhysicalRow::Constant(i) => format!("const {i}"),
        PhysicalRow::Universe(i) => format!("univ {i}"),
        PhysicalRow::Pi(a, b) => format!("pi {} {}", key(a), key(b)),
        PhysicalRow::Lambda(a, b) => format!("lam {} {}", key(a), key(b)),
        PhysicalRow::Apply(a, b) => format!("app {} {}", key(a), key(b)),
    };
    println!("physical row {} {fields}", key(handle));
}

fn emit(arena: &TermArena, h: TermHandle, seen: &mut Vec<TermHandle>) {
    if seen.contains(&h) {
        return;
    }
    let t = arena.get(h);
    for (child, _) in t.bound_children() {
        emit(arena, child, seen);
    }
    row(h, &t);
    seen.push(h);
}

fn emit_declarations(rows: &[Declaration]) {
    for d in rows {
        let ordinary = u32::from(matches!(d.kind, DeclarationKind::Ordinary));
        let body = d.body.map(key).unwrap_or_else(|| "-".to_owned());
        println!(
            "physical declaration {ordinary} {} {} {body}",
            d.level_arity,
            key(d.ty)
        );
    }
}

fn declaration_case() {
    let mut arena = TermArena::new();
    let sort = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let [ty, value, alias, goal_argument] = [0, 1, 2, 3].map(|declaration| {
        arena.insert(Term::Constant {
            declaration,
            levels: vec![],
        })
    });
    let rows = vec![
        Declaration::assumption(0, sort),
        Declaration::assumption(0, ty),
        Declaration::definition(0, ty, value),
        Declaration::assumption(0, ty),
        Declaration::assumption(0, ty),
    ];
    // This requested type reduces to ty. Its discarded argument names an
    // assumption the witness cannot reach. Ordinal 4 is unused by either root.
    let family = arena.insert(Term::Lambda {
        domain: ty,
        body: ty,
    });
    let goal = arena.insert(Term::Apply {
        function: family,
        argument: goal_argument,
    });
    let certificate = MathematicalCertificate::with_signature(rows.clone(), vec![], alias, goal);
    verify_mathematical_certificate(&mut arena, &certificate, &mut Budget::default()).unwrap();
    let grants = certificate_assumption_closure(&arena, &certificate);
    println!("physical case names");
    let ordinals: Vec<_> = grants.iter().map(u32::to_string).collect();
    println!("physical grants {}", ordinals.join(" "));
    let mut seen = Vec::new();
    let prefix = check_signature(&mut arena, &rows[..2], &mut Budget::default()).unwrap();
    let successor = infer_type(&mut arena, &Context::empty(), sort, &mut Budget::new(0)).unwrap();
    assert!(matches!(
        arena.get(successor),
        Term::Sort(Sort::Type(Level::Constant(1)))
    ));
    let free = arena.insert(Term::Variable(0));
    let maximum = arena.insert(Term::Sort(Sort::Type(Level::Constant(u32::MAX))));
    for (term, expected) in [
        (
            free,
            CoreError::UnboundVariable {
                index: 0,
                context_depth: 0,
            },
        ),
        (maximum, CoreError::LevelOverflow),
    ] {
        assert_eq!(
            infer_type(&mut arena, &Context::empty(), term, &mut Budget::new(0)),
            Err(expected)
        );
    }
    println!(
        "physical leaves {} {} {}",
        key(successor),
        key(free),
        key(maximum)
    );
    let reused =
        mathematical_kernel::extend_signature(&mut arena, &prefix, &[], &mut Budget::new(0))
            .unwrap();
    assert_eq!(reused.declarations(), &rows[..2]);
    let extended = mathematical_kernel::extend_signature(
        &mut arena,
        &prefix,
        &rows[2..],
        &mut Budget::default(),
    )
    .unwrap();
    assert_eq!(extended.declarations(), rows.as_slice());
    let future_body = Declaration::definition(0, ty, goal_argument);
    let failure = mathematical_kernel::extend_signature(
        &mut arena,
        &prefix,
        &[future_body],
        &mut Budget::default(),
    )
    .unwrap_err();
    assert_eq!(failure.declaration, 2);
    assert!(matches!(
        failure.error,
        CoreError::UnknownDeclaration {
            declaration: 3,
            signature_len: 2
        }
    ));
    assert_eq!(prefix.declarations(), &rows[..2]);
    let context = Context::empty().with_signature(prefix);
    let alias_type_result = infer_type(&mut arena, &context, ty, &mut Budget::default()).unwrap();
    let alias_body_result =
        infer_type(&mut arena, &context, value, &mut Budget::default()).unwrap();
    println!(
        "physical prefix {} {} {} {}",
        key(ty),
        key(value),
        key(alias_type_result),
        key(alias_body_result)
    );
    for h in [
        sort,
        ty,
        value,
        alias,
        goal,
        successor,
        free,
        maximum,
        alias_type_result,
        alias_body_result,
    ] {
        emit(&arena, h, &mut seen);
    }
    emit_declarations(&rows);
    println!("physical roots {} {}", key(alias), key(goal));
    // A declaration body cannot use itself or a later assumption of the same type.
    for (ordinal, handle) in [(2, alias), (3, goal_argument)] {
        let mut forward = rows.clone();
        forward[2].body = Some(handle);
        let failure =
            check_signature_with_attribution(&mut arena, &forward, &mut Budget::default())
                .expect_err("the body must be checked before its declaration is appended");
        assert_eq!(failure.declaration, 2);
        assert!(
            matches!(failure.error, CoreError::UnknownDeclaration { declaration, signature_len: 2 } if declaration == ordinal)
        );
    }
    let mut wrong = rows;
    wrong[2].body = Some(ty);
    let failed =
        check_signature_with_attribution(&mut arena, &wrong, &mut Budget::default()).unwrap_err();
    assert_eq!(failed.declaration, 2);
    assert!(matches!(failed.error, CoreError::TypeMismatch { expected, .. } if expected == ty));
    let changed = MathematicalCertificate::with_signature(wrong, vec![], alias, goal);
    assert!(verify_mathematical_certificate(&mut arena, &changed, &mut Budget::default()).is_err());
}

fn root_checks() {
    let mut arena = TermArena::new();
    let low = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let high = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let term = arena.insert(Term::Variable(0));
    let low_context = Context::empty().extend(low);
    let high_context = Context::empty().extend(high);
    let inferred = infer_type(&mut arena, &low_context, term, &mut Budget::default()).unwrap();
    mathematical_kernel::check_type(&mut arena, &low_context, term, low, &mut Budget::default())
        .unwrap();

    // Change the goal alone, then the binder alone. The refusal must preserve
    // the caller's requested handle and identify the type of this same variable.
    for (context, goal, actual_type) in [(&low_context, high, low), (&high_context, low, high)] {
        let error = mathematical_kernel::check_type(
            &mut arena,
            context,
            term,
            goal,
            &mut Budget::default(),
        )
        .expect_err("root check accepted a different type");
        let CoreError::TypeMismatch { expected, actual } = error else {
            panic!("root check returned another refusal: {error:?}");
        };
        assert_eq!(expected, goal);
        assert!(arena.structurally_equal(actual, actual_type));
    }
    println!("physical case rootcheck");
    let mut seen = Vec::new();
    for h in [low, high, inferred] {
        emit(&arena, h, &mut seen);
    }
    println!(
        "physical roots {} {} {}",
        key(inferred),
        key(low),
        key(high)
    );
}

fn sort_case() {
    use mathematical_kernel::{infer_sort, weak_head_normalize};

    let mut arena = TermArena::new();
    let u2 = arena.insert(Term::Sort(Sort::Type(Level::Constant(2))));
    let u3 = arena.insert(Term::Sort(Sort::Type(Level::Constant(3))));
    let variable = arena.insert(Term::Variable(0));
    let lambda = arena.insert(Term::Lambda {
        domain: u3,
        body: variable,
    });
    let beta = arena.insert(Term::Apply {
        function: lambda,
        argument: u2,
    });
    let [alias, subject, non_type] = [0, 1, 2].map(|declaration| {
        arena.insert(Term::Constant {
            declaration,
            levels: vec![],
        })
    });
    let rows = [
        Declaration::definition(0, u3, beta),
        Declaration::assumption(0, alias),
        Declaration::assumption(0, subject),
    ];
    let signature = check_signature(&mut arena, &rows, &mut Budget::default()).unwrap();
    let context = Context::empty().with_signature(signature.clone());
    let inferred = infer_type(&mut arena, &context, subject, &mut Budget::default()).unwrap();
    let head =
        weak_head_normalize(&mut arena, &signature, inferred, &mut Budget::default()).unwrap();
    let pair_budget = 3;
    let mut shared = Budget::new(pair_budget);
    let left_head = weak_head_normalize(&mut arena, &signature, inferred, &mut shared).unwrap();
    assert_eq!(left_head, head);
    let left_remaining = shared.remaining();
    let right_head = weak_head_normalize(&mut arena, &signature, beta, &mut shared).unwrap();
    assert_eq!(right_head, head);
    let right_remaining = shared.remaining();
    assert_eq!((left_remaining, right_remaining), (1, 0));
    let mut short = Budget::new(pair_budget - 1);
    assert_eq!(
        weak_head_normalize(&mut arena, &signature, inferred, &mut short).unwrap(),
        left_head
    );
    assert!(matches!(
        weak_head_normalize(&mut arena, &signature, beta, &mut short),
        Err(CoreError::StepCeiling)
    ));
    mathematical_kernel::check_type(&mut arena, &context, subject, beta, &mut Budget::default())
        .unwrap();
    let Sort::Type(Level::Constant(level)) =
        infer_sort(&mut arena, &context, subject, &mut Budget::default()).unwrap()
    else {
        panic!("expected a relevant literal universe");
    };
    assert_eq!(level, 2);
    let requested = arena.insert(Term::Sort(Sort::Type(Level::Constant(2))));
    assert_ne!(head, requested);
    mathematical_kernel::check_type(
        &mut arena,
        &context,
        subject,
        requested,
        &mut Budget::default(),
    )
    .unwrap();
    assert!(matches!(
        mathematical_kernel::check_type(&mut arena, &context, subject, u3, &mut Budget::default()),
        Err(CoreError::TypeMismatch { expected, .. }) if expected == u3
    ));
    assert!(
        matches!(infer_sort(&mut arena, &context, non_type, &mut Budget::default()),
        Err(CoreError::NotASort { term, actual_type }) if term == non_type && actual_type == subject)
    );
    // An empty-level unfold must return the selected body's key, even when a
    // different live key denotes exactly the same compound lambda.
    let same_tree = arena.insert(Term::Lambda {
        domain: u3,
        body: variable,
    });
    assert_ne!(lambda, same_tree);
    let function_type = arena.insert(Term::Pi {
        domain: u3,
        codomain: u3,
    });
    let functions = [
        Declaration::definition(0, function_type, same_tree),
        Declaration::definition(0, function_type, lambda),
    ];
    let functions = check_signature(&mut arena, &functions, &mut Budget::default()).unwrap();
    let unfolded =
        weak_head_normalize(&mut arena, &functions, subject, &mut Budget::default()).unwrap();
    assert_eq!(unfolded, lambda);
    let open = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    assert_eq!(
        mathematical_kernel::instantiate_levels(&mut arena, open, &[]),
        Err(0)
    );

    println!("physical case exposure");
    println!("physical level {level}");
    println!("physical budget {pair_budget} {left_remaining} {right_remaining}");
    let mut seen = Vec::new();
    for h in [
        u3, beta, alias, subject, non_type, inferred, head, requested,
    ] {
        emit(&arena, h, &mut seen);
    }
    emit_declarations(&rows);
    println!(
        "physical roots {} {} {} {} {} {} {} {} {}",
        key(subject),
        key(inferred),
        key(head),
        key(beta),
        key(lambda),
        key(u2),
        key(u3),
        key(variable),
        key(requested)
    );
}

// The lambda enters the scheduled driver. Its body looks past the lambda
// binder to a Pi annotation whose two occurrences of A are both open.
fn variable_writer_case() {
    let mut arena = TermArena::new();
    let u0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let u1 = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let a = arena.insert(Term::Variable(0));
    let earlier_a = arena.insert(Term::Variable(1));
    let annotation = arena.insert(Term::Pi {
        domain: a,
        codomain: earlier_a,
    });
    let context = Context::empty().extend(u0).extend(annotation);
    let query = arena.insert(Term::Variable(1));
    let lambda = arena.insert(Term::Lambda {
        domain: u1,
        body: query,
    });
    let roots = [u0, annotation, u1, query, lambda];
    println!("physical case varbefore");
    let mut before = Vec::new();
    for h in roots {
        emit(&arena, h, &mut before);
    }
    println!(
        "physical roots {} {} {} {} {}",
        key(u0),
        key(annotation),
        key(u1),
        key(query),
        key(lambda)
    );
    let before_inference = arena.len();
    let parent = infer_type(&mut arena, &context, lambda, &mut Budget::default()).unwrap();
    let Term::Pi {
        domain,
        codomain: child,
    } = arena.get(parent)
    else {
        panic!("lambda inference returned a non-Pi");
    };
    assert_eq!(domain, u1);
    // The inferred domain type is a scratch row outside the returned Pi.
    // This fresh arena has no removals, so scan the live slots allocated by
    // this call and require exactly one literal U2.
    let mut domain_types = ((before_inference + 1)..=arena.len())
        .map(|slot| TermHandle::from_arena_index(u32::try_from(slot).unwrap()))
        .filter(|&h| matches!(arena.get(h), Term::Sort(Sort::Type(Level::Constant(2)))));
    let domain_type = domain_types.next().expect("inference did not allocate U2");
    assert!(domain_types.next().is_none());
    println!("physical case varafter");
    let mut after = Vec::new();
    for h in roots {
        emit(&arena, h, &mut after);
    }
    emit(&arena, parent, &mut after);
    emit(&arena, domain_type, &mut after);
    println!("physical roots {} {} {}", key(child), key(parent), key(domain_type));
}

fn open_beta_case() {
    let mut arena = TermArena::new();
    let u = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let zero = arena.insert(Term::Variable(0));
    let one = arena.insert(Term::Variable(1));
    let argument = arena.insert(Term::Apply {
        function: zero,
        argument: one,
    });
    let inside = arena.insert(Term::Apply {
        function: one,
        argument: zero,
    });
    let body = arena.insert(Term::Lambda {
        domain: zero,
        body: inside,
    });
    let lambda = arena.insert(Term::Lambda { domain: u, body });
    let parent = arena.insert(Term::Apply {
        function: lambda,
        argument,
    });
    let mut before = Vec::new();
    println!("physical case betabefore");
    emit(&arena, parent, &mut before);
    println!(
        "physical roots {} {} {}",
        key(body),
        key(argument),
        key(parent)
    );
    let result = mathematical_kernel::weak_head_normalize(
        &mut arena,
        &Default::default(),
        parent,
        &mut Budget::default(),
    )
    .unwrap();
    println!("physical case betaafter");
    let mut after = Vec::new();
    emit(&arena, parent, &mut after);
    emit(&arena, result, &mut after);
    println!("physical roots {}", key(result));
}

// Both occurrences of x on the left share a row. The right term uses
// separate rows for x; changing only its last occurrence to y breaks equality.
fn open_comparison_case() {
    let mut arena = TermArena::new();
    let domain = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let result_function = arena.insert(Term::Pi {
        domain,
        codomain: domain,
    });
    let function_type = arena.insert(Term::Pi {
        domain,
        codomain: result_function,
    });
    let context = Context::empty()
        .extend(function_type)
        .extend(domain)
        .extend(domain);
    let mut application = |share, last_index| {
        let f = arena.insert(Term::Variable(2));
        let x = arena.insert(Term::Variable(1));
        let last = if share {
            x
        } else {
            arena.insert(Term::Variable(last_index))
        };
        let first = arena.insert(Term::Apply {
            function: f,
            argument: x,
        });
        arena.insert(Term::Apply {
            function: first,
            argument: last,
        })
    };
    let shared = application(true, 1);
    let separate = application(false, 1);
    let different = application(false, 0);
    for (other, equal) in [(separate, true), (different, false)] {
        assert_eq!(arena.structurally_equal_shifted(shared, other, 0), equal);
        assert_eq!(
            mathematical_kernel::convertible(
                &mut arena,
                &context,
                shared,
                other,
                domain,
                &mut Budget::default(),
            )
            .unwrap(),
            equal
        );
    }
    println!("physical case opencompare");
    let mut seen = Vec::new();
    for h in [shared, separate, different] {
        emit(&arena, h, &mut seen);
    }
    println!(
        "physical roots {} {} {}",
        key(shared),
        key(separate),
        key(different)
    );
}

mod pi_comparison;

// Reusing the same literal across a binder needs one successor allocation.
// A second live handle with the same literal needs its own inference entry.
fn cached_leaf_case() {
    let mut arena = TermArena::new();
    let u = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let same_sort = arena.insert(arena.get(u));
    let mut infer_lambda = |domain, body, context: &Context, allocations| {
        let term = arena.insert(Term::Lambda { domain, body });
        let before = arena.len();
        let returned = infer_type(&mut arena, context, term, &mut Budget::default()).unwrap();
        assert_eq!(arena.len() - before, allocations);
        let Term::Pi {
            domain: actual,
            codomain,
        } = arena.get(returned)
        else {
            panic!("expected a function type")
        };
        assert_eq!(actual, domain);
        (term, returned, codomain)
    };
    let (shared, inferred, successor) = infer_lambda(u, u, &Context::empty(), 2);
    let (distinct, second, separate) = infer_lambda(u, same_sort, &Context::empty(), 3);
    assert_ne!(successor, separate);
    assert!(arena.structurally_equal(successor, separate));
    let named_body = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![],
    });
    let alias = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![],
    });
    let declarations = [
        Declaration::assumption(0, u),
        Declaration::definition(0, u, named_body),
    ];
    let signature = check_signature(&mut arena, &declarations, &mut Budget::default()).unwrap();
    let context = Context::empty().with_signature(signature);
    let named = arena.insert(Term::Lambda {
        domain: alias,
        body: alias,
    });
    let before = arena.len();
    let ty = infer_type(&mut arena, &context, named, &mut Budget::default()).unwrap();
    assert_eq!(arena.len() - before, 1);
    assert!(
        matches!(arena.get(ty),Term::Pi { domain, codomain } if domain == alias && codomain == u)
    );
    mathematical_kernel::check_type(&mut arena, &context, named, ty, &mut Budget::default())
        .unwrap();
    let wrong_witness =
        mathematical_kernel::check_type(&mut arena, &context, alias, ty, &mut Budget::default());
    assert!(
        matches!(wrong_witness, Err(CoreError::TypeMismatch { expected, actual }) if expected == ty && actual == u)
    );
    let error = mathematical_kernel::check_type(
        &mut arena,
        &context,
        alias,
        named_body,
        &mut Budget::default(),
    )
    .unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { expected, .. } if expected == named_body));
    println!("physical case leafcache");
    let mut seen = Vec::new();
    for root in [shared, inferred, distinct, second, named, ty, named_body] {
        emit(&arena, root, &mut seen);
    }
    emit_declarations(&declarations);
    println!(
        "physical roots {} {} {} {} {} {}",
        key(u),
        key(same_sort),
        key(successor),
        key(separate),
        key(alias),
        key(named_body)
    );
}

mod inference_tree;

fn main() {
    inference_tree::run();
    cached_leaf_case();
    variable_writer_case();
    pi_comparison::run();
    open_comparison_case();
    open_beta_case();
    root_checks();
    sort_case();
    binder_writes();
    declaration_case();
    let mut arena = TermArena::new();
    let u = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let var = arena.insert(Term::Variable(0));
    let id = arena.insert(Term::Lambda {
        domain: var,
        body: var,
    });
    let polymorphic = arena.insert(Term::Lambda {
        domain: u,
        body: id,
    });
    let result = infer_type(
        &mut arena,
        &Context::empty(),
        polymorphic,
        &mut Budget::default(),
    )
    .unwrap();
    let c = arena.insert(Term::Constant {
        declaration: 7,
        levels: vec![],
    });
    let app = arena.insert(Term::Apply {
        function: c,
        argument: polymorphic,
    });
    println!("physical case inference");
    let mut seen = Vec::new();
    for h in [polymorphic, result, app] {
        emit(&arena, h, &mut seen);
    }
    println!(
        "physical roots {} {} {}",
        key(polymorphic),
        key(result),
        key(app)
    );

    let applied = arena.insert(Term::Apply {
        function: polymorphic,
        argument: var,
    });
    let actual = infer_type(
        &mut arena,
        &Context::empty().extend(u),
        applied,
        &mut Budget::default(),
    )
    .unwrap();
    println!("physical case application");
    let mut application_rows = Vec::new();
    emit(&arena, applied, &mut application_rows);
    emit(&arena, actual, &mut application_rows);
    println!("physical roots {} {}", key(applied), key(actual));

    let mut raw = Arena::<Term>::new();
    let old = raw.insert(Term::Variable(99));
    let domain = raw.insert(Term::Sort(Sort::Type(Level::Constant(3))));
    let local = raw.insert(Term::Variable(0));
    assert!(raw.free(old));
    let parent = raw.insert(Term::Pi {
        domain,
        codomain: local,
    });
    assert_eq!(old.arena_index(), parent.arena_index());
    assert_ne!(old.generation(), parent.generation());
    assert!(parent.arena_index() < domain.arena_index());
    println!("physical case reused");
    for h in [domain, local, parent] {
        row(h, raw.try_get(h).unwrap());
    }
    println!("physical roots {} {} {}", key(parent), key(old), key(local));

    assert!(raw.free(domain));
    let replacement = raw.insert(Term::Sort(Sort::Type(Level::Constant(9))));
    assert_eq!(replacement.arena_index(), domain.arena_index());
    assert!(raw.try_get(domain).is_none());
    println!("physical case dangling");
    for h in [replacement, local, parent] {
        row(h, raw.try_get(h).unwrap());
    }
    println!("physical roots {}", key(parent));

    assert!(ordinary_row(&Term::Sort(Sort::Strict(Level::Constant(0)))).is_none());
    assert!(
        ordinary_row(&Term::Constant {
            declaration: 7,
            levels: vec![Level::Constant(0)]
        })
        .is_none()
    );
    assert!(ordinary_row(&Term::Sort(Sort::Type(Level::Parameter(0)))).is_none());
    assert!(ordinary_row(&Term::Dummy).is_none());
}
