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

## Verification of shipped Rust expressions

Verus verifies that the shipped body of `Level::maximum` returns the mathematical maximum for every pair of recursive universe levels under every natural-number assignment of their parameters. It also checks individual operations from the Rust normalizer. These include saving the right branch and advancing to the left, incrementing the successor offset, computing the constant floor, retaining the greater parameter offset, and clearing a floor dominated by a selected offset. For the last operation, the contract requires the selected offset to be a lower bound for the value represented by all parameter contributions.

The [extraction script](check_rust.py) checks the repository's compiler pin and the exact reviewed `term.rs` Git blob (`7e6eba1ae313e134feae22aefa0662d68a3526f0`). It copies the `Level` and `NormalLevel` declarations, the complete `maximum` body, and the selected statements and expressions into the [Verus contracts](obligations.rs.in). Verus checks their native Rust integer widths. The closed successor's extracted `checked_add` returns `None` exactly at `u32::MAX`. The normalizer's plain additions require `offset < u64::MAX` for successor and `value + offset ≤ u64::MAX` for a constant leaf, with the latter sum interpreted mathematically.

Install Verus `0.2026.11.22.1ce6a59` and its requested Rust toolchain. On Windows x86-64 the toolchain is `1.100.0-x86_64-pc-windows-msvc` and the official release zip's SHA-256 is `3e7d238871baf6fe90d4fa978ee2fdf99f2f4589b198e3eeb1f2ddc7038f08a5`. [Pinned Verus release](https://github.com/verus-lang/verus/releases/tag/release%2F0.2026.11.22.1ce6a59)

```sh
python -B check_rust.py --verus /path/to/verus
```

On Windows x86-64 the checker reported nine verified obligations, including the recursive specification. Each of four separate mutations caused exactly one failure. Removing either overflow precondition exposed a possible arithmetic overflow. Computing the minimum of two closed constants and reversing the floor-dominance comparison each broke its postcondition. The script retains the generated source and verifier logs under `target/verus-proof/` by default.

## The normalization loop

Verus also checks the complete traversal under two explicit standard-library contracts and one input bound. For every valuation and every natural-number bound, the output floor and shifted parameter offsets all lie below or equal to the bound exactly when the input level evaluates below or equal to it. This characterizes the natural-number value of the output for every valuation.

The input bound requires the level evaluated with all parameters set to zero to fit in `u64`. It places no restriction on the valuations used in the semantic theorem. The loop invariant proves that every pending successor increment and constant-plus-offset addition fits, starting from this one precondition. The number of unvisited nodes strictly decreases through every loop iteration.

The [loop checker](check_loop.py) reads the same reviewed Rust function and adds ghost arguments, invariants and assertions for Verus. It moves two executable expressions unchanged into adapters with trusted contracts. The entry update must set the named key to the greater of its previous and new offsets, inserting the new offset if absent and preserving other keys. If the maximum-offset test succeeds, some actual key must have an offset at least as large as the floor. Verus uses its standard specifications for the empty map and vector. It checks the rest of the traversal against these contracts, including the final floor update. [Proof and adapter contracts](normalizer.rs.in)

```sh
python -B check_loop.py --verus /path/to/verus
```

The loop check verifies eight obligations. Five mutations exercise its assumptions and conclusion. Removing the input bound breaks initialization. Saving the wrong branch or recording a parameter at key zero breaks the invariant. Permitting floor absorption without a witnessing map entry breaks the result. Ignoring the constant floor breaks the corollary that matching output fields imply equal input values.

## From Rust equality to equal universe values

Under the same input bound and two adapter contracts, Verus proves that when Omega's `levels_equal` returns true, both inputs evaluate to the same natural number under every assignment. The entry-update adapter also promises to preserve the standard library's map well-formedness invariant. That invariant allows Verus to apply its standard specification for iterating over the map. The proof adds no project assumption about equality.

The [equality checker](check_equality.py) runs `mbx rustc` on the pinned `mathematical-kernel` package with Rust 1.100.0 and checks the expansion of `#[derive(PartialEq)]`. Rust compares the constant floors and then the maps. For the map operator, the checker pins the standard-library source and resolves its borrowed iterator conversion. Rust checks the lengths, zips the entries in iteration order, and requires every pair of keys and values to compare equal. Verus proves this implies equality of the entire map views using its bundled iterator contracts. [Rust map comparison](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/alloc/src/collections/btree/map.rs#L2613-L2617)

The generated verification code expands those two operator calls, gives intermediate values names and adds ghost arguments and assertions. The Rust package expansion and standard-library operations must match the reviewed expressions for the check to run. This link relies on the small extraction script, rustc, Verus and its standard-library specifications. [Equality proof](equality.rs.in)

```sh
rustup component add rust-src --toolchain 1.100.0
python -B check_equality.py --verus /path/to/verus
```

The composed proof verifies eleven obligations. Dropping the map length check, comparing keys alone, ignoring the constant floor, or comparing the left input with itself each breaks the proof. The script retains generated source and logs under `target/verus-equality/`.

The two map contracts and the input bound still qualify the result. The Verus denotation and the Lean denotation are separately defined, and their equivalence has not been mechanically proved. Completeness of universe equality and type checking as a whole remain open.

## Universe ordering

Omega uses `level_leq` to check the universe of a constructor field against the universe of the inductive family. If the function returns true, the left expression must be at most the right expression under every natural-number assignment to the parameters. Lean proves this by comparing the values at the all-zero assignment and then bounding every left parameter by the right offset for that same parameter. [Lean theorem](UniverseLevels.lean)

Verus proves the same implication for the extracted Rust decision and normalizer. It checks the two comparisons, the map lookup and the universal test over the left iterator. The extraction inlines the pinned standard library's `Option::is_some_and` match. The value maximum uses an additional contract: the largest offset bounds every entry and, when nonzero, occurs at some entry. The input bound and map-update contracts of the normalizer still apply. Three controls drop the floor comparison, ignore parameter offsets, or always look up parameter zero. [Source extraction](check_order.py) · [Verus proof](order.rs.in)
