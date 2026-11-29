# Dispatching a recursor reduction

A recursor computes by selecting the case for the constructor of its major argument. Verus checks which constructor, fields, operands and universe levels the pinned weak-head normalizer sends to `reduce_recursor`. It also checks when the normalizer declines the reduction, which surrounding frames survive, and what happens when normalization or the reduction fails.

## What is checked

1. Looking up a constant first checks its declaration. A retained declaration stays opaque. A declaration with a body takes the unfolding branch. Only a bodyless, non-retained declaration with recursor metadata can enter the recursor branch, using the record for that exact declaration. The other branches' subsequent computation is outside this theorem.
2. Dispatch requires the exact universe count and at least one application per required operand. Every frame in the consumed suffix must point to the function slot of an application. A projection in slot zero fails this test. An outer projection beyond the suffix survives. Arguments are collected innermost first in the order of an ordinary left-associated application.
3. The last required operand is the major. The normalizer recursively requests its weak-head form using the same signature, retention policy and remaining budget. The constructor matcher walks the resulting application's function links to a head constant and reverses the collected operands. It requires recorded constructor metadata, the target family and the exact sum of the parameter and field counts. The returned ordinal is the registered constructor ordinal. It drops precisely the uniform parameter prefix and forwards every field in order.
4. A successful match spends one further reduction step. If that charge fails, no frame is popped and no reduction call occurs. On success, the call receives the current recursor declaration, its complete level vector, its record, all required recursor operands, the constructor ordinal and the field vector. The proof records these inputs even when `reduce_recursor` returns an error.
5. A reused prefix must be a real chain of application nodes from the **current** recursor, carrying precisely its parameters, motives and minor cases in order. The zero-length case reuses the recursor itself. If an earlier reduction changed an application head, the normalizer passes `None`; the reducer may then rebuild the prefix. Once dispatch consumes the required suffix, the remaining frames stay in order.

## Proof boundaries

The runner checks Git blobs for `conversion.rs`, `inductive.rs` and `signature.rs` at the repository pin. It uses the actual universe datatype and extracts the arithmetic, guards, selected operands, constructor test and reduction calls. The proofs project the frame iterator, reversed range, slice copy and early breaks to indexed control flow. They verify each loop against an independent specification over ordered sequences. The head-selection adapter projects the control flow preceding recursor dispatch. [Source projections](check.py) · [Spine and frame proofs](dispatch.rs.in) · [Dispatch and error propagation](caller.rs.in) · [Declaration selection](head.rs.in)

The proof requires stable, live rows with strictly descending function edges, faithful signature lookup, representable argument counts, and an admitted constructor table whose ordinals are valid indices for the recursor and its minors. The matcher reads the family and counts from those records. It does not verify constructor universe arguments or compare uniform parameter values. The typing and registration rules must justify those relationships for well-typed calls.

The recursive major normalizer and the reduction body are explicit interfaces. Their results may succeed or fail. The dispatch theorem checks the inputs, propagated result and budget accounting around those calls. Mathematical correctness of the resulting reduct, type preservation, and termination of the entire weak-head normalizer remain separate obligations.

## Running it

```text
python -B -m soundness.iota_dispatch.check --verus PATH/TO/verus
```

The public kernel regression checks an intact prefix by handle identity, uses a beta-redex to force prefix rebuilding, and normalizes a delayed major with an exact budget. It also checks a projection inside and outside the required application suffix, a foreign constructor, too few constructor fields, the wrong universe count, an undersaturated recursor and retention. The model's thirteen mutations exercise incorrect dispatch decisions and altered call arguments. [Public kernel regression](cases.rs)
