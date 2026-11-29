use mathematical_kernel::{
    Budget, Context, CoreError, Declaration, Level, Sort, Term, TermArena, TermHandle,
    check_signature, check_type, convertible, convertible_retaining, infer_sort,
};

fn constant(arena: &mut TermArena, ordinal: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration: ordinal,
        levels: vec![],
    })
}
fn identity(
    arena: &mut TermArena,
    ty: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> TermHandle {
    arena.insert(Term::Id { ty, left, right })
}

fn main() {
    let mut arena = TermArena::new();
    let u = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let defs = [
        Declaration::definition(0, u, two),
        Declaration::definition(0, two, zero),
        Declaration::definition(0, two, one),
    ];
    let signature = check_signature(&mut arena, &defs, &mut Budget::default()).unwrap();
    let ctx = Context::empty().with_signature(signature);
    let a = constant(&mut arena, 0);
    let z = constant(&mut arena, 1);
    let o = constant(&mut arena, 2);
    let ordinary = identity(&mut arena, two, zero, one);
    let rows = [
        ("carrier", identity(&mut arena, a, zero, one), 0b001),
        ("left endpoint", identity(&mut arena, two, z, one), 0b010),
        ("right endpoint", identity(&mut arena, two, zero, o), 0b100),
        ("whole identity", identity(&mut arena, a, z, o), 0b111),
    ];
    for (name, alias, affected) in rows {
        for (l, r) in [(ordinary, alias), (alias, ordinary)] {
            assert_eq!(
                infer_sort(&mut arena, &ctx, l, &mut Budget::default()),
                Ok(Sort::Type(Level::Constant(0)))
            );
            assert_eq!(
                convertible(&mut arena, &ctx, l, r, u, &mut Budget::default()),
                Ok(true)
            );
            for mask in 0..8 {
                let expected = mask & affected == 0;
                assert_eq!(
                    convertible_retaining(
                        &mut arena,
                        &ctx,
                        l,
                        r,
                        u,
                        &mut Budget::default(),
                        &|ordinal| mask & (1 << ordinal) != 0
                    ),
                    Ok(expected),
                    "{name}, retention mask {mask:03b}, comparing {l:?} with {r:?}"
                );
            }
        }
        println!("{name}: all eight retention policies matched in both directions");
    }
    let different_left = identity(&mut arena, two, one, one);
    let different_right = identity(&mut arena, two, zero, zero);
    let swapped = identity(&mut arena, two, one, zero);
    let reflexivity = arena.insert(Term::Refl {
        ty: two,
        value: zero,
    });
    let other_carrier = identity(&mut arena, different_right, reflexivity, reflexivity);
    let proof = arena.insert(Term::Variable(0));
    for (name, other) in [
        ("different well-formed carrier", other_carrier),
        ("different left", different_left),
        ("different right", different_right),
        ("swapped endpoints", swapped),
    ] {
        for (l, r) in [(ordinary, other), (other, ordinary)] {
            assert_eq!(
                convertible(&mut arena, &ctx, l, r, u, &mut Budget::default()),
                Ok(false)
            );
            let result = check_type(&mut arena, &ctx.extend(l), proof, r, &mut Budget::default());
            assert!(
                matches!(result,Err(CoreError::TypeMismatch{actual,expected}) if actual==l && expected==r),
                "{name} mismatch diagnostic: {result:?}"
            );
        }
        println!("{name}: conversion false and exact TypeMismatch in both directions");
    }
    // The type Two itself is not an inhabitant of Two.
    let malformed = identity(&mut arena, two, zero, two);
    for (l, r) in [(ordinary, malformed), (malformed, ordinary)] {
        let result = convertible(&mut arena, &ctx, l, r, u, &mut Budget::default());
        assert!(
            matches!(result,Err(CoreError::TypeMismatch{expected,actual}) if expected==two && arena.get(actual)==Term::Sort(Sort::Type(Level::Constant(0)))),
            "ill-typed endpoint diagnostic: {result:?}"
        );
    }
    println!(
        "ill-typed endpoint: TypeMismatch(expected=Two, actual=Type(0)) in both operand orders"
    );
}
