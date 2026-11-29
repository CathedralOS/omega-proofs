# Universe-level equality

When Omega compares two `Type` sorts, it normalizes their universe levels and compares the resulting forms. Lean proves that equality in our model implies equal natural-number values for every assignment of its parameters. An executable comparison exercises the corresponding decision in the pinned Rust kernel. [Omega implementation](https://github.com/CathedralOS/Omega/blob/a23d6d7c3f2836c6f2beeebee2587edc5ccfa291/source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/term.rs#L278-L331)

The syntax contains constants, parameters, successor and maximum. For example, the maximum of `u + 1` and `1` always equals `u + 1`. The normalizer records the largest constant and the largest offset of each parameter. It clears the constant when an offset alone reaches that bound under every assignment, including the all-zero assignment.

In [UniverseLevels.lean](UniverseLevels.lean), `traversal_terminates` constructs a finite run of the modeled work stack for every syntax tree. `loop_result_sound` proves that a completed run preserves its input's value after clearing the dominated constant. `normalize_preserves` and `levelsEqual_sound` establish that the functional normalizer and its equality decision preserve the same semantics. Lean 4.36.0 reports no axioms for the traversal construction and reports `propext` and `Quot.sound` for the three semantic proofs.

From this directory, with the repository's pinned Lean on PATH and the pinned Omega checkout in `../../.omega`, run

```sh
lean --run UniverseLevels.lean comparisons.tsv
mbx run --locked -- comparisons.tsv
```

Lean writes the expressions and its entire expected equality matrix. The [Rust receiver](src/main.rs) decodes each expression directly into the kernel's public `Level` constructors and calls `mathematical_kernel::sorts_equal` on each pair of `Sort::Type` values. The 89 expressions comprise every syntax tree through four constructors over constants 0 and 1 and parameters 0 and 1, plus nine cases involving the largest `u32` literal or parameter index. At Omega `a23d6d7c`, all 7,921 ordered comparisons agreed, including 505 equalities.

Two independent mutations distinguish the checks. Dropping the successor's offset increment from the modeled `Step.successor` breaks the Lean proof at that transition. Flipping the first matrix bit makes the Rust receiver report disagreement at constant zero compared with itself.

The remaining implementation obligation is a proof that the Rust loop refines the Lean transitions for all representable inputs. This includes the correspondence between `BTreeMap` and the model's sorted list of offsets, the stack representation, and the bounds of Rust's `u64` additions. The semantic theorem proves soundness in one direction. Completeness of level equality, the kernel's separate level-ordering decision, and the rest of type checking remain outside this proof.
