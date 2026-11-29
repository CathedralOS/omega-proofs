# The induction hypothesis for one recursive field

Omega reduces a recursor on a constructor by applying its minor premise to the constructor fields and their induction hypotheses. This proof checks the term built for **one** recursive field, for any number of binders and indices. It also checks the helper that substitutes constructor arguments underneath those binders.

For a field at position `j` with `r` argument binders, the resulting term has the following form. Variable zero denotes the innermost binder.

```text
λ x₀ : D₀. … λ xᵣ₋₁ : Dᵣ₋₁.
  (liftʳ targetPrefix) I₀ … Iₖ₋₁ ((liftʳ field[j]) (var (r−1)) … (var 0))
```

Each index template sees all `r` binders. Each domain template `Dₘ` sees just the `m` preceding binders. Both receive the inductive universe arguments and the parameters followed by fields strictly before `j`. The vacuous lists give the ordinary first-order case `targetPrefix field[j]`.

**Lean results.** `success_exact` starts from a successful return of the projected Rust loop. It derives that every required universe instantiation succeeded and identifies the resulting term with the displayed form. `individual_exact` gives the forward statement when the templates instantiate successfully. The proof uses separate inductions over effectful folds and identifies the left-to-right child applications with a descending list of de Bruijn indices. It checks failures at the first bad index and at an inner binder domain evaluated before an outer one.

`under_exact` proves that wrapping in dummy lambdas, instantiating the telescope, and peeling the same number of lambdas computes simultaneous substitution lifted across the intervening binders. It works for any dummy-domain interpretation. `under_typed` proves that a well-typed simultaneous substitution transports both a template and its type through an arbitrary dependent telescope. A concrete open-term example checks that an argument entering beneath two binders remains free and that both local variables keep their bindings. [Telescope instantiation](../telescope/) · [Dependent typing](../dependent/)

## Source connection and limits

[The runner](check.py) checks the pinned compiler revision, the committed `inductive.rs` blob, and the working file's Git hash. It extracts the per-field loop from `reduce_recursor`, checks its complete statement sequence, and translates its operands, loops, shifts, slices, error construction and level-instantiation depths to Lean. It checks the complete body of `instantiate_under` and projects the dummy wrapping and peeling. Rust's `as u32` operations on shifts and variable indices are represented by reduction modulo 2³². The canonical-form theorem requires `r < 2³²`; the success-of-level-instantiation theorem has no such assumption.

The loop theorem quantifies over term operations. Applying it to live handles requires that insertion represents the given constructor, that old handles remain live, and that successful shift and instantiation have their stated meaning. Rust's slice preconditions, representable capacity `np + j`, and any bounds needed by the called shifts or substitutions remain caller premises. The error index and arity are preserved. The scoped substitution theorem uses the variable, sort, Pi, lambda and application fragment of the dependent calculus. It does not establish that a particular recursive field, motive, target prefix, or complete inductive reduction is well typed. Prefix selection and outer minor-premise assembly belong to the enclosing reduction. [Shift](../term_shift/) · [Term substitution](../term_substitution/) · [Universe substitution](../term_levels/) · [Recursive-field metadata](../inductive/)

## Run

```text
python -B -m soundness.iota_hypothesis.check --lean /path/to/lean --compiler .omega
```

The run checks eight exact axiom reports. All use only Lean's `propext` and, where needed, `Quot.sound`. Eleven in-memory changes to the pinned Rust must invalidate the named theorem. They alter the universe slice, prior-field slice, two lifts, index order, variable order, index depth, domain depth, lambda order, final application, and dummy wrapper body. The generated `Hypothesis.olean` exports the general constructor theorem for composition. The default output directory is `.out/iota-hypothesis/`.
