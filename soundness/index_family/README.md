# Which telescope did the kernel admit?

The Verus proof follows the first phase of `check_inductive_block` and the signature append immediately after it. If those phases succeed, each published family row comes from the type on the corresponding input declaration. The theorem covers any nonempty mutual block, including members with zero parameters or zero indices and members with different numbers of indices.

For each member, the proof recovers the following facts.

- The declaration has the prescribed mutual ordinal, block size, parameter count, constructor count and shared universe arity. It has no body. Sort inference accepted its original type in the preceding signature with no local bindings.
- Peeling starts at that original type. Each weak-head result must expose a Pi binder or end in a relevant sort. Each Pi contributes its domain in order, extends the context by that domain, and moves to its codomain. The terminal sort supplies that member's recorded universe level.
- The first `num_params` domains become the parameter sequence. Every remaining domain becomes an index, in order. Fewer than `num_params` binders cause an error. The first member supplies the block's shared parameters. For each later member, sort inference checks the expected parameter in the context of preceding **first-member** parameters. Conversion compares the actual domain to that expected domain at the inferred sort, with retention disabled.
- Each member's index count equals the length of its own published index vector. Validation uses the incoming signature throughout. After all members succeed the signature contains the original prefix followed by precisely these declarations in order, with its earlier metadata intact.

`check.py` checks the compiler revision and the reviewed source blobs. It extracts the two Rust phases into `Family.rs.in`, translating iterator ranges, the equal-length zip, and the count map into indexed loops. It reuses the constructor-parsing proof's context and signature operations. Error locations, allocation, and budget accounting are outside the projection. The theorem starts after the header bounds check, with an in-bounds family range and a signature matching the declaration prefix.

Term handles and universe levels stand for opaque identities; the proof uses only equality on them. It assumes faithful live-arena reads, the judgments returned by successful sort inference and conversion, a faithful sort insertion, and normalization at the supplied signature. For termination it assumes a rank that decreases from each successfully exposed Pi to its codomain. These contracts leave the semantics of the calls and the connection to Lean's typed conversions open. The result identifies the stored telescope; it supplies the family inputs assumed by the constructor parser at the level of this projection.

## Run

```text
python -B -m soundness.index_family.check --verus PATH_TO_PINNED_VERUS
```

The integrated entry point is `check(verus, compiler, out)`. It preserves the generated Rust and Verus output for every case. Fourteen single-source mutations cover the preceding signature, declaration type, first cursor, scope extension, split point, strict terminal sort, parameter conversion and retention, shared parameter context, published domains and level, count map, member ordinal and final signature order.
