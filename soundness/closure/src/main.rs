use mathematical_kernel::{
    Budget, Context, Declaration, Level, Sort, Term, TermArena, check_signature,
    declare_inductive_family, infer_type, judgment_assumption_closure,
};

fn main() {
    for use_b in [false, true] {
        for assume_c in [false, true] {
            let mut arena = TermArena::new();
            let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
            let constants: Vec<_> = (0..=10)
                .map(|declaration| {
                    let levels = if declaration == 10 {
                        vec![Level::Constant(0)]
                    } else {
                        vec![]
                    };
                    arena.insert(Term::Constant {
                        declaration,
                        levels,
                    })
                })
                .collect();
            let a_type = constants[0];
            let a = constants[1];
            let mut declarations = vec![
                Declaration::assumption(0, universe),  // A : Type
                Declaration::assumption(0, a_type),    // a : A
                Declaration::assumption(0, a_type),    // b : A
                Declaration::definition(0, a_type, a), // p : A := a
                Declaration::definition(0, a_type, constants[if use_b { 2 } else { 3 }]),
                if assume_c {
                    Declaration::assumption(0, a_type)
                } else {
                    Declaration::definition(0, a_type, constants[4])
                },
                Declaration::definition(0, universe, a_type), // F : Type := A
                Declaration::definition(0, constants[6], constants[5]), // v : F := c
            ];
            let family = constants[8];
            let constructor_type = arena.insert(Term::Pi {
                domain: a_type,
                codomain: family,
            });
            declarations.extend(declare_inductive_family(
                &mut arena,
                8,
                0,
                0,
                universe,
                &[constructor_type],
            ));
            let signature =
                check_signature(&mut arena, &declarations, &mut Budget::default()).unwrap();
            let context = Context::empty().with_signature(signature.clone());
            let nested = arena.insert(Term::Id {
                ty: a_type,
                left: constants[7],
                right: a,
            });
            let candidates = [
                constants[3],
                constants[4],
                constants[5],
                constants[7],
                nested,
                family,
                constants[9],
                constants[10],
            ];
            for &root in &candidates {
                infer_type(&mut arena, &context, root, &mut Budget::default()).unwrap();
            }
            for mask in 0..256_u32 {
                let mut roots: Vec<_> = candidates
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, root)| *root)
                    .collect();
                // Shared subterms and repeated roots must have the same closure.
                if let Some(&first) = roots.first() {
                    roots.push(first);
                }
                let indices = judgment_assumption_closure(&arena, &signature, &roots);
                let bits = indices.into_iter().fold(0_u32, |bits, i| bits | 1 << i);
                println!("{use_b} {assume_c} {mask} {bits}");
            }
        }
    }
}
