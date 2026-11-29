# What the single-proof receiver authorizes

A successful call to Omega’s `verify_mathematical_proof_actual` binds a proof to the source identity and full carrier key supplied by the caller. Verus checks that the input is a mathematical proof, that the decoded certificate came from that proof’s bytes, and that the certificate has an empty local context and zero universe parameters. Success also requires that the kernel accepted the original judgment and every ordinal in its dependency closure belongs to the caller’s grants. If the receiver reports missing grants, its reported set is exactly the closure minus the approved ordinals. [Production receiver](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs#L753-L811)

The carrier-key constructor replaces the proof term with the expected type and preserves the ordered signature, local context and universe arity before encoding. This lets different proofs of the same judgment share a key while binding grant indices to the full signature. The receiver proves byte equality with the caller’s key. The separate `exact_request` theorem derives equality with an independently chosen semantic judgment if the encoder distinguishes that judgment from every different carrier. That encoding property is an explicit premise. [Carrier-key construction](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs#L587-L604)

## Connection to Rust

The [source checker](check.py) verifies three Git blobs and extracts the four production bodies for key construction, preparation, grant checking and the public receiver. It also extracts the certificate and declaration layouts. Four operations carry external contracts in the [Verus proof](Receiver.rs.in).

| Operation | Assumption on success |
|---|---|
| Decoder | The returned evidence represents the judgment in the exact supplied bytes. |
| Encoder | The bytes represent the complete supplied semantic judgment. |
| Mathematical kernel | The original decoded judgment checked successfully. Arena additions preserve that judgment for the following grant check. |
| Dependency closure | The returned set gives the dependency ordinals for that same judgment. |

The source checker adapts three standard-library expressions for Verus. It borrows the source string as a string slice before comparing, compares the full key by length and corresponding bytes, and realizes set difference by inserting each ungranted ordinal into a fresh ordered set. Verus proves the latter two adapters implement exact sequence inequality and exact set difference. These adapters rely on standard collection contracts. The proof also rewrites error constructors into equivalent closures for `map_err`. This gate covers the explicit single-proof API. The other admission paths and host policy are described in [admission](../admission/README.md).

## Reproduction

Run `python -B soundness/receiver/check.py` with the project’s pinned compiler checkout and Verus. The gate verifies 12 obligations. Eleven in-memory mutations exercise an omitted source, open context, nonzero level arity, ignored caller key, unrelated input bytes, an admitted non-mathematical variant, an omitted signature in the carrier key, retention of the proof term in that key, an omitted kernel check, an omitted grant check and ignored ungranted dependencies. Each must fail one verification obligation. The gate then runs the existing production test that distinguishes an implication key from the complete signature key and rejects an ungranted ordinal. [Production test](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs#L636-L702)
