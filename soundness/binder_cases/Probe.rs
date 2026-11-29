use mathematical_kernel::{
    Budget, Context, CoreError, Level, Sort, Term, TermArena, TermHandle, check_type, convertible,
    infer_sort,
};

#[derive(Clone, Copy, Debug)]
enum Binder {
    Pi,
    Sigma,
}

impl Binder {
    fn other(self) -> Self {
        match self {
            Self::Pi => Self::Sigma,
            Self::Sigma => Self::Pi,
        }
    }

    fn bind(self, arena: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        arena.insert(match self {
            Self::Pi => Term::Pi { domain, codomain },
            Self::Sigma => Term::Sigma { domain, codomain },
        })
    }
}

enum PolyCase {
    Direct,
    Beta,
    WrongEndpoint,
}

struct Terms {
    universe: TermHandle,
    two: TermHandle,
    empty: TermHandle,
    zero: TermHandle,
    outer: TermHandle,
    free: TermHandle,
    reduced_domain: TermHandle,
    reduced_outer: TermHandle,
}

impl Terms {
    fn new(arena: &mut TermArena) -> Self {
        let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let two = arena.insert(Term::Two);
        let empty = arena.insert(Term::Empty);
        let zero = arena.insert(Term::Variable(0));
        let outer = arena.insert(Term::Variable(2));
        let free = arena.insert(Term::Variable(3));
        // Type-level beta at the outer domain, and value-level beta under three binders.
        let identity_type = arena.insert(Term::Lambda {
            domain: universe,
            body: zero,
        });
        let reduced_domain = arena.insert(Term::Apply {
            function: identity_type,
            argument: two,
        });
        let identity_value = arena.insert(Term::Lambda {
            domain: two,
            body: zero,
        });
        let reduced_outer = arena.insert(Term::Apply {
            function: identity_value,
            argument: outer,
        });
        Self {
            universe,
            two,
            empty,
            zero,
            outer,
            free,
            reduced_domain,
            reduced_outer,
        }
    }

    // (x : A), (unused : B), (y : Two), Id Two endpoint y.
    fn family(
        &self,
        arena: &mut TermArena,
        binder: Binder,
        outer_domain: TermHandle,
        middle_domain: TermHandle,
        endpoint: TermHandle,
    ) -> TermHandle {
        let body = arena.insert(Term::Id {
            ty: self.two,
            left: endpoint,
            right: self.zero,
        });
        let inner = binder.bind(arena, self.two, body);
        let middle = binder.other().bind(arena, middle_domain, inner);
        binder.bind(arena, outer_domain, middle)
    }

    fn polymorphic(&self, arena: &mut TermArena, binder: Binder, case: PolyCase) -> TermHandle {
        // (A : Type 0), (x : A), (y : A), Id A x y. A moves from #0 to #1 to #2.
        let one = arena.insert(Term::Variable(1));
        let (y_type, endpoint) = match case {
            PolyCase::Direct => (one, one),
            PolyCase::WrongEndpoint => (one, self.zero),
            PolyCase::Beta => {
                let id_type = arena.insert(Term::Lambda {
                    domain: self.universe,
                    body: self.zero,
                });
                let y_type = arena.insert(Term::Apply {
                    function: id_type,
                    argument: one,
                });
                let id_value = arena.insert(Term::Lambda {
                    domain: self.outer,
                    body: self.zero,
                });
                let x = arena.insert(Term::Apply {
                    function: id_value,
                    argument: one,
                });
                (y_type, x)
            }
        };
        let equality = arena.insert(Term::Id {
            ty: self.outer,
            left: endpoint,
            right: self.zero,
        });
        let y = binder.bind(arena, y_type, equality);
        let x = binder.other().bind(arena, self.zero, y);
        binder.bind(arena, self.universe, x)
    }
}

fn compare(
    arena: &mut TermArena,
    terms: &Terms,
    left: TermHandle,
    right: TermHandle,
    expected: bool,
    level: u32,
    name: &str,
) {
    let ctx = Context::empty();
    let sort = Sort::Type(Level::Constant(level));
    let universe = arena.insert(Term::Sort(sort.clone()));
    for family in [left, right] {
        assert_eq!(
            infer_sort(arena, &ctx, family, &mut Budget::default()),
            Ok(sort.clone()),
            "{name} formation"
        );
    }
    for (a, b) in [(left, right), (right, left)] {
        assert_eq!(
            convertible(arena, &ctx, a, b, universe, &mut Budget::default()),
            Ok(expected),
            "{name} conversion"
        );
        let result = check_type(arena, &ctx.extend(a), terms.zero, b, &mut Budget::default());
        if expected {
            assert_eq!(result, Ok(()), "{name} checking");
        } else {
            assert!(
                matches!(result,Err(CoreError::TypeMismatch{expected: demanded,actual: inferred}) if demanded==b && inferred==a),
                "{name} wrong mismatch diagnostic for {a:?} against {b:?}: {result:?}"
            );
        }
    }
    let check = if expected {
        "Ok"
    } else {
        "TypeMismatch(expected=requested,actual=inferred)"
    };
    println!(
        "{name} | both Type({level}) | both directions convertible={expected} | check_type={check}"
    );
}

fn main() {
    let mut arena = TermArena::new();
    let t = Terms::new(&mut arena);
    for b in [Binder::Pi, Binder::Sigma] {
        let label = format!("{b:?}");
        let left = t.family(&mut arena, b, t.two, t.two, t.outer);
        let domain_beta = t.family(&mut arena, b, t.reduced_domain, t.two, t.outer);
        let right = t.family(&mut arena, b, t.reduced_domain, t.two, t.reduced_outer);
        let wrong_domain = t.family(&mut arena, b, t.two, t.empty, t.outer);
        let wrong_scope = t.family(&mut arena, b, t.two, t.two, t.zero);
        let free = t.family(&mut arena, b, t.two, t.two, t.free);
        compare(
            &mut arena,
            &t,
            left,
            domain_beta,
            true,
            0,
            &format!("{label} domain beta"),
        );
        compare(
            &mut arena,
            &t,
            left,
            right,
            true,
            0,
            &format!("{label} domain and scoped body beta"),
        );
        compare(
            &mut arena,
            &t,
            left,
            wrong_domain,
            false,
            0,
            &format!("{label} changed middle domain"),
        );
        compare(
            &mut arena,
            &t,
            left,
            wrong_scope,
            false,
            0,
            &format!("{label} outer endpoint changed to inner"),
        );
        // Isolate the outer constructor, preserving both children exactly.
        let (domain, codomain) = match arena.get(left) {
            Term::Pi { domain, codomain } | Term::Sigma { domain, codomain } => (domain, codomain),
            _ => unreachable!(),
        };
        let wrong_head = b.other().bind(&mut arena, domain, codomain);
        compare(
            &mut arena,
            &t,
            left,
            wrong_head,
            false,
            0,
            &format!("{label} changed outer constructor"),
        );
        let poly = t.polymorphic(&mut arena, b, PolyCase::Direct);
        let poly_beta = t.polymorphic(&mut arena, b, PolyCase::Beta);
        let poly_wrong = t.polymorphic(&mut arena, b, PolyCase::WrongEndpoint);
        compare(
            &mut arena,
            &t,
            poly,
            poly_beta,
            true,
            1,
            &format!("{label} polymorphic dependent domains and body beta"),
        );
        compare(
            &mut arena,
            &t,
            poly,
            poly_wrong,
            false,
            1,
            &format!("{label} polymorphic endpoint x changed to y"),
        );
        let ctx = Context::empty();
        let bad = CoreError::UnboundVariable {
            index: 3,
            context_depth: 3,
        };
        assert_eq!(
            infer_sort(&mut arena, &ctx, free, &mut Budget::default()),
            Err(bad.clone())
        );
        for (x, y) in [(left, free), (free, left)] {
            assert_eq!(
                convertible(&mut arena, &ctx, x, y, t.universe, &mut Budget::default()),
                Err(bad.clone())
            );
        }
        println!(
            "{label} escaping endpoint | infer_sort and conversion: UnboundVariable(index=3,depth=3)"
        );
    }
}
