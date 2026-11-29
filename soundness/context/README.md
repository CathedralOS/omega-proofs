# Kernel context lookup

Omega numbers variables backwards from the most recent binder. The stored type
of variable `i` was written before that binder entered the context. Looking it
up under the current binders must shift it by `i + 1`.

Verus checks the two Rust function bodies extracted from Omega's pinned
`typing.rs`. For every context and every `u32` index, lookup succeeds exactly
when the context contains the index and the shift distance fits in `u32`. On
success it passes the binding at position `len − i − 1`, cutoff zero, and
distance `i + 1` to the shift operation, then returns its result. On refusal
it makes no shift call. The proof records the arguments and result of that
operation. Its implementation and the general weakening theorem remain separate
obligations. [Extracted functions and controls](check.py) · [Verus contract](lookup.rs.in)

The previous source checked the vector position using `usize` before computing
the shift in `u32`. Verus rejects the original increment at the upper bound on
64-bit hosts. It also rejects separate mutations that read the wrong slot or
shift by the variable index.
