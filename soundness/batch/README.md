# What a successful batch checks

If Omega's batch checker returns success, every input ordinal has a signature that passed formation, a context whose bindings passed sort checking against their preceding bindings, and a term that passed type checking against that certificate's expected type and universe arity. A cached signature can supply the result of formation only when its entire ordered declaration vector matches after import into the destination arena.

The [Verus frame](Frame.rs.in) proves a stronger cache property. A hit returns the first matching formation result and leaves the cache untouched. A successful miss appends exactly one entry and preserves the prior entries. Refusing a signature on a miss leaves the cache untouched. The key includes each declaration's kind and kind-specific fields, universe arity, type handle, optional body handle and position. A handle comparison includes both its arena index and generation. A cache hit still checks the current context and the current term against its own expected type.

The outer-loop invariant covers every earlier ordinal. On a failure, the wrapper reports the ordinal it was attempting from either error site, and all earlier ordinals passed. A rejection can reflect resource exhaustion. The theorem makes no claim that the rejected judgment is mathematically false. [Production batch entry point](https://github.com/CathedralOS/Omega/blob/0179159a78020cc6f17540c6fa867dbfce6a242c/source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/certificate.rs#L16-L57)

## Connection to the implementation

The checker validates the pinned Rust wrapper and its call to the shared certificate context driver. It extracts the ordered cache-key comparison, the declaration fields and kinds, handle equality, and the two constructors that attach the signature and universe arity. The wrapper translation makes iteration, signature lookup and error propagation explicit. The context driver checks each binding under its preceding bindings, then checks the witness and expected type with the same inference cache. [Batch source adapter](check.py) · [Shared context driver proof](../certificate/check.py)

The standalone frame assumes that import relocates the complete judgment, that signature formation returns the token for the supplied declarations, and that a successful context check establishes the supplied judgment. The integrated proof connects those calls to the foreign-arena importer, declaration formation, and extracted context driver. Primitive arena and typing judgments remain explicit assumptions. [Integrated batch proof](../batch_import/README.md)

## Reproduction

With the project’s pinned Omega checkout and Verus available, run `python -B -m soundness.batch.check`. Verus checks 14 obligations. Ten source mutations exercise signature equality, cache lookup, the saved signature key, omitted bindings, the witness, the expected type, universe arity, skipped ordinals and incorrect ordinal attribution at both import and judgment failure. Two tests also call the compiled public batch API across distinct arenas and exercise context or signature refusal and shared-budget exhaustion. [Rust batch tests](https://github.com/CathedralOS/Omega/blob/0179159a78020cc6f17540c6fa867dbfce6a242c/source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/certificate.rs#L273)
