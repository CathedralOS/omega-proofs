# Substitution through nested binders

Omega uses substitution when applying a dependent function. Verus checks that the projected Rust `substitute(body, argument)` returns a handle denoting capture-avoiding replacement of variable zero throughout the body. The theorem includes the actual shift worklist that lifts the argument beneath intervening binders. It applies to shared subterms reached at different binder depths.

At depth `d`, replacement preserves variables below `d`, substitutes the argument shifted by `d` for variable `d`, and subtracts one from indices greater than `d`. It preserves each constructor and its non-child payload and recurses through its ordered children with the original binder counts. The public wrapper starts at zero. The proof includes the reuse comparison against the binding summary, both branches of the scoped memo table, and reconstruction of changed nodes. It derives termination from finite unfolded syntax for the outer operation and each nested shift. [Verus source projection](check.py) · [Variable and subtree equations](replacement.rs.in)

## Arithmetic and arena premises

The root body and argument must denote finite terms in a coherent interpretation of live arena handles. Every binder addition along a body path must fit in `u32`. At each matching variable of positive depth `d`, shifting the argument from cutoff zero by `d` must meet the shift theorem's bounds. This requires that the cutoff plus each intervening binder count inside the argument fits, and that adding `d` to each free index there fits. At depth zero the shift returns its argument directly. Paths that caching or subtree reuse could skip are included in these sufficient bounds. The greater-index branch proves subtraction safe from its comparison alone. [Shift theorem](../term_shift/)

The projected program shares one arena interpretation between the shift and substitution calls. It requires that reading a handle gives the represented variable or constructor, enumerating its slots gives the ordered children and binder counts, inserting a variable returns a handle for that variable, rebuilding returns the original constructor with the new children, and a reported binding bound is sound. It assumes storage capacity, stable meanings of existing live handles, and the Verus container models and hash-key law. The separate arena proofs establish successful insertion's fresh-handle lookup and preservation of live rows, and sound binding bounds relative to constructor interpretation. Connecting those concrete rows and ordered child operations to the fixed unfolded-tree interpretation across all actual allocations remains a refinement obligation. [Arena proofs](../arena/)

## Connection to dependent typing

Lean proves `encoded_plug` for every well-scoped argument and body in the dependent variable, sort, Pi, lambda and application fragment. Erasing the dependent calculus's `plug` result and encoding it gives exactly the encoded body's replacement by the encoded argument. A second theorem checks an open argument beneath two lambdas, including a variable bound by the inner lambda and an index beyond the removed binder. Both theorems report only Lean's `propext` and `Quot.sound`.

The runner reads the Verus `lift` and `replace` equations, translates their variable cases and ordered child recursion into Lean, and reads the Pi, lambda and application binder counts directly from the pinned Rust layout. Lean represents ordered children by a finite family and Verus uses a sequence of binder-count and child pairs. The Python translation between these representations is trusted and refuses unrecognized equation shapes. Sort payloads are encoded by a parameter supplied to the Lean theorem. The correspondence with actual arena constructor and payload identities still depends on the stated interpretation. [Lean proof](Plug.lean.in) · [Equation translation](equations.py)

## Reproduce

From the proof repository run:

```text
python -B -m soundness.term_substitution.check --lean <lean> --verus <verus>
```

At Omega `67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd`, Verus `0.2026.11.22.1ce6a59` verifies 49 obligations. Five independent mutations each fail one obligation. They capture the argument, keep an index that should decrease, replace an internally bound variable, drop a binder during traversal, or remove the nested shift bound. Lean 4.36.0 also rejects a wrong lambda binder count and a capture introduced in the Verus replacement equation before translation. Sources and diagnostics are written to `.out/term-substitution/`.
