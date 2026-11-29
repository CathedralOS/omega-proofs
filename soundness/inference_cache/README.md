# Reusing an inferred type

The kernel can visit the same term handle under two different binders in one typing query. A variable at index zero can denote a Boolean in one branch and an inhabitant of the empty type in another. Verus checks that an open term's cache entry identifies its complete ordered sequence of local binder handles. Returning to a sibling of the same depth cannot reuse the first sibling's entry unless every binder agrees.

The pinned `judgments::drive` clones its initial context and constructs a fresh `InferredTypes` with empty maps. One drive therefore owns the signature, universe-parameter arity and ordered initial binders that give its entries meaning. The remaining binders can change during inference and comparison. The verifier checks that saving a current length, pushing a binder and restoring a saved prefix preserve the initial context. The source check inventories these accesses in the driver and its comparison routines. The proof assumes each restoration receives its corresponding saved depth. The correctness of all recursive continuations and their evaluation order is a separate scheduler obligation.

## What Verus checks

`InferredTypes::scope` compares the current binder suffix with the previously active one, discards previously active binders after the common prefix, then interns every remaining binder. A fresh edge receives the number of previously stored edges plus one. An existing edge returns its original identifier. The proof tracks the ordered binder sequence of every allocated identifier through arbitrary calls. It proves that old meanings survive restoration and extension and that the returned identifier denotes precisely the requested suffix.

The lookup and insertion proof reads the actual `Infer` guard, closedness test, lookup key, saved continuation and insertion from `typing.rs`. A hit supplies the type stored at the exact term and scope. A miss saves both. The witness for a suspended request remains valid across later interning. Insertion preserves the typing invariant when the child supplies its successful inference judgment for that request. Comparisons carrying a retained-declaration policy can request inference on particular terms. The policy belongs to the comparison and its Boolean verdict. The cache admits only type inference, whose operation carries the term handle alone.

## Closed input and result types

When `required_bindings(term)` returns `Some(0)`, the kernel shares scope zero across local binder suffixes. Both `Some(n)` for positive `n` and an unknown bound use the actual binder sequence. Sound sharing needs a derivation of the inferred input **and its returned type** without free local binders. A closed input judged against an arbitrary convertible type does not by itself establish that the type is closed.

Lean checks two facts for the dependent core. An empty-local-context derivation weakens into any local context at the same universe arity, and the term obtained by lifting a closed term is independent of renaming the target's binders. Both theorems report `propext` and `Quot.sound`. The Rust-to-core correspondence for the complete term language, correctness of the arena's closedness summaries, and ground synthesis for each production inference rule remain assumptions. The [arena proof](../arena/README.md) covers authentication and storage of the summary.

## Source and checks

The runner requires the pinned checkout and `typing.rs` Git blob. It unfolds the production slice iterator into an indexed while loop, expands the last-element option, and uses the standard map contracts for lookup, insertion, and `entry(...).or_insert(...)`. The verifier proves the fresh-identifier arithmetic, scope invariant and cache results using those contracts. It assumes sufficient address-space capacity for the size-plus-one calculation and stable identities for valid term handles. It proves initial-context preservation and partial correctness of cache operations. It does not establish normalization cost, budget equivalence or whole-kernel typing soundness.

`python -B soundness/inference_cache/check.py` runs Verus, its 16 discriminating changes to the production logic, three independent source audit controls, four focused kernel tests, and the two Lean theorems. Set `LEAN` to the pinned executable and `VERUS` when the prover is outside the usual cache. [Verus proof](Cache.rs.in) · [Lean weakening](Ground.lean) · [Runner](check.py)
