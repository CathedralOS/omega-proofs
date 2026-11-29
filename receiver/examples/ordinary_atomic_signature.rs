use mathematical_kernel::{
    Budget, CoreError, Declaration, Level, MathematicalCertificate, Sort, Term, TermArena,
    check_signature_with_attribution, verify_mathematical_certificate,
};

fn main() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let empty = arena.insert(Term::Empty);
    let top = arena.insert(Term::Sort(Sort::Type(Level::Constant(u32::MAX))));
    let rows = vec![
        Declaration::assumption(0, empty),
        Declaration::definition(2, two, zero),
        Declaration::definition(1, two, one),
    ];
    check_signature_with_attribution(&mut arena, &rows, &mut Budget::default()).unwrap();
    let accepted = MathematicalCertificate::with_signature(rows.clone(), vec![], zero, two);
    verify_mathematical_certificate(&mut arena, &accepted, &mut Budget::default()).unwrap();

    // The witness and goal stay fixed. Every changed row is unused by the witness.
    for (row, reason) in [
        (Declaration::definition(2, empty, zero), 0),
        (Declaration::assumption(2, zero), 1),
        (Declaration::assumption(2, top), 2),
    ] {
        let mut changed = rows.clone();
        changed[1] = row;
        let failure =
            check_signature_with_attribution(&mut arena, &changed, &mut Budget::default())
                .expect_err("the invalid declaration must be refused");
        assert_eq!(failure.declaration, 1);
        assert!(matches!(
            (reason, failure.error),
            (0, CoreError::TypeMismatch { .. })
                | (1, CoreError::NotASort { .. })
                | (2, CoreError::LevelOverflow)
        ));
        let packet = MathematicalCertificate::with_signature(changed, vec![], zero, two);
        assert!(
            verify_mathematical_certificate(&mut arena, &packet, &mut Budget::default()).is_err()
        );
    }
    println!("Ordinary atomic signatures: formed, wrong body, non-type, overflow.");
}
