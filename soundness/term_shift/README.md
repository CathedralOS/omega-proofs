# Shifting variables through a shared term

Verus checks that the projected Rust `shift` returns a handle whose unfolded syntax is the capture-avoiding de Bruijn shift of its input. This single postcondition covers the public zero-amount path, the scope-indexed memo table, subtree reuse, variable leaves, binder descent and ordered reconstruction.

For a cutoff `d` and amount `k`, the reference function `lift(t,d,k)` keeps variable indices below `d` and adds `k` to every other index. At a constructor it retains the constructor and its non-child payload, visits the children in order, and increases each child's cutoff by the binder count on that edge. A handle can occur in several parents, including at different cutoffs. The proof invariant records the answer for each pair of handle and cutoff.

The theorem quantifies over finite unfolded syntax. Its arena interpretation must agree with each handle's head and ordered edges. For a nonzero amount, every cutoff plus the next edge's binder count and every shifted index plus the amount must fit in `u32`. This sufficient condition also covers paths a successful reuse check may skip. For a zero amount, `shift` returns its input at any representable cutoff. The two Rust `checked_add(...).expect(...)` operations can panic outside the bound when execution reaches them.

The proof derives its termination measure from the syntax. A variable costs one unit. A constructor costs two units plus the cost of each child occurrence. Verus checks that expanding one pending handle into its children and a finish action reduces the measure. The extra work counted for shared occurrences affects only the proof.

## Source and remaining contracts

The runner checks the pinned revision and the reviewed blob for `substitution.rs` before assembling the proof. It specializes the existing [remap worklist projection](../remapping/) to the Shift operation, joins the [extracted leaf and child-scope branches](../remap_leaves/) to it, and extracts the public wrapper and the comparison in the reuse guard. The projection expresses iterator loops as index loops and the optional reuse check as a match. The proof establishes the correctness of this source-linked projection.

Five contracts still connect its fixed interpretation of handles to live Rust storage.

| Adapter | Required property |
| --- | --- |
| `node` | Reading a handle identifies the represented variable index or a non-variable head. |
| `slots` | The returned children have the represented order and binder counts, within the source's four-slot limit. |
| `insert` | Inserting a variable succeeds and returns a handle denoting exactly that index. |
| `rebuild` | Replacing the children succeeds and retains the original constructor, non-child payload and ordered binder counts. |
| `required_bindings` | A reported bound `n` guarantees that all free variables are below `n`, accounting for intervening binders. Returning no bound always allows traversal. |

A concrete arena refinement must show the input handles are live, these adapters satisfy their contracts for the calls made, and insertion preserves previously observed meanings. The model assumes successful storage operations and does not account for allocator or handle-space exhaustion. It uses Verus's standard vector and hash-map contracts and requires its equality/hash key law for the projected integer handle and cutoff pair. The theorem concerns shifting. General term substitution, preservation of typing and correctness of the entire kernel require additional proofs.

## Reproduction

From the proof repository, run the pinned Verus executable through the checker.

```text
python -B -m soundness.term_shift.check --verus <path-to-verus>
```

At Omega `67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd`, Verus `0.2026.11.22.1ce6a59` discharges 31 obligations. The runner also requires Verus to reject each of five changes independently. They leave a variable at the cutoff unshifted, discard a binder on descent, reuse a subtree one binder too early, discard a changed child during reconstruction, or remove the arithmetic premise from the public theorem. Generated sources and diagnostics are in `.out/term-shift/`.
