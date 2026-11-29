use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, DeclarationKind, Level, Sort, Term, TermArena,
    TermHandle, check_signature_with_attribution, convertible, declare_mutual_inductive_family,
    infer_type,
};

fn constant(a: &mut TermArena, d: u32) -> TermHandle {
    a.insert(Term::Constant {
        declaration: d,
        levels: vec![],
    })
}

fn main() {
    let mut a = TermArena::new();
    let u = a.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let bit = a.insert(Term::Two);
    let var = a.insert(Term::Variable(0));
    let prefix = Declaration::definition(0, u, bit);
    // A : Type and B : Two -> Type start after the prefix.
    let a_ty = constant(&mut a, 1);
    let b_ty = constant(&mut a, 2);
    let b_indexed = a.insert(Term::Pi {
        domain: bit,
        codomain: u,
    });
    let bx = a.insert(Term::Apply {
        function: b_ty,
        argument: var,
    });
    let ctor_b = a.insert(Term::Pi {
        domain: bit,
        codomain: bx,
    });
    let mut ds = vec![prefix];
    ds.extend(declare_mutual_inductive_family(
        &mut a,
        1,
        0,
        0,
        &[u, b_indexed],
        &[(0, a_ty), (1, ctor_b)],
    ));
    let signature = check_signature_with_attribution(&mut a, &ds, &mut Budget::default()).unwrap();
    assert_eq!(signature.len(), 7);
    let b_rec = 6;
    let supplied = ds[b_rec].ty;
    let ctx = Context::with_level_arity(ds[b_rec].level_arity).with_signature(signature);
    let sort = infer_type(&mut a, &ctx, supplied, &mut Budget::default()).unwrap();
    let id = a.insert(Term::Lambda {
        domain: sort,
        body: var,
    });
    let redex = a.insert(Term::Apply {
        function: id,
        argument: supplied,
    });
    assert_eq!(
        convertible(&mut a, &ctx, redex, supplied, sort, &mut Budget::default()),
        Ok(true)
    );
    println!(
        "nonzero-base two-member declaration accepted; final recursor beta expansion convertible"
    );
    for (case, idx, expect) in [
        ("body", 6, CoreError::InvalidInductiveDeclaration),
        ("arity", 6, CoreError::InvalidInductiveDeclaration),
        ("owner", 6, CoreError::InvalidInductiveDeclaration),
        ("other_member_type", 6, CoreError::InvalidRecursorType),
        ("beta_expansion", 6, CoreError::InvalidRecursorType),
        ("first_failure", 5, CoreError::InvalidRecursorType),
    ] {
        let mut changed = ds.clone();
        match case {
            "body" => changed[b_rec].body = Some(var),
            "arity" => changed[b_rec].level_arity = 0,
            "owner" => changed[b_rec].kind = DeclarationKind::Recursor { inductive: 1 },
            "other_member_type" => changed[b_rec].ty = ds[5].ty,
            "beta_expansion" => changed[b_rec].ty = redex,
            "first_failure" => {
                changed[5].ty = ds[b_rec].ty;
                changed[b_rec].body = Some(var);
            }
            _ => unreachable!(),
        }
        let result = check_signature_with_attribution(&mut a, &changed, &mut Budget::default())
            .expect_err(case);
        assert_eq!(result.declaration, idx, "{case}");
        assert_eq!(result.error, expect, "{case}");
        println!("{case} refused at declaration {idx} with {expect:?}");
    }
}
