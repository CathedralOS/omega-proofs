use mathematical_kernel::{Level, Sort, sorts_equal};
use std::mem::size_of;

const _: () = assert!(size_of::<Level>() >= 2 && usize::BITS <= 64);

fn allocation_starts(root: &Level) -> Vec<usize> {
    fn visit<'a>(child: &'a Level, starts: &mut Vec<usize>, pending: &mut Vec<&'a Level>) {
        starts.push(std::ptr::from_ref(child).addr());
        pending.push(child);
    }
    let mut starts = Vec::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        match node {
            Level::Constant(_) | Level::Parameter(_) => {}
            Level::Successor(k) => visit(k, &mut starts, &mut pending),
            Level::Maximum(l, r) => {
                visit(l, &mut starts, &mut pending);
                visit(r, &mut starts, &mut pending);
            }
        }
    }
    starts.sort_unstable();
    starts
}

fn main() {
    let bind = Level::Parameter(0);
    let block = Level::Maximum(Box::new(bind.clone()), Box::new(bind));
    let nested = Level::Successor(Box::new(block.clone()));
    let template = Level::Maximum(Box::new(nested), Box::new(block));
    let argument = Level::Successor(Box::new(Level::Constant(u32::MAX)));
    let result = template.instantiate(&[argument]).unwrap();
    let starts = allocation_starts(&result);
    // Four substituted arguments contribute four successor boxes to the seven original boxes.
    assert_eq!(starts.len(), 11);
    assert!(starts.windows(2).all(|w| {
        w[0].checked_add(size_of::<Level>())
            .is_some_and(|end| end <= w[1])
    }));
    let expected = Level::Successor(Box::new(Level::Successor(Box::new(Level::Constant(
        u32::MAX,
    )))));
    assert!(sorts_equal(&Sort::Type(result), &Sort::Type(expected)));
    println!(
        "Instantiated 4 parameters, checked {} disjoint boxed nodes of {} bytes, and compared the rebuilt level.",
        starts.len(),
        size_of::<Level>()
    );
}
