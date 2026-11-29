# Receiving a caller's indexed theorem roster

If the indexed receiver succeeds, every theorem the caller requested has exactly one supplied row. Its witness type-checks against the requested mathematical statement. Each assumption reachable from that witness appears in the supplied row's ordered list and belongs to the grant set the caller returned for the matching requested row. The theorem covers empty rosters, arbitrary row order and equal, possibly nonzero, universe arities.

The public entry point is `verify_indexed_theorem_roots` in Omega's `source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs` at line 1061 of `67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd`. The claim applies when a consumer calls that entry point. The pinned source exports it as an API. [Receiver in Omega](../../.omega/source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs)

## What success establishes

* The matching relation uses the checked source declaration in its owning identity tables, the ensure ordinal, the evidence parameter position, and the type name resolved in each module. The position is in bounds in the supplied declaration. Its semantic declaration, callable and type names are present and nonempty. The receiver rejects a missing candidate, multiple candidates and a repeated match. The proof counts the remaining unmarked rows to establish coverage of the entire requested roster.
* The receiver decodes each matched pair. Both mathematical contexts are empty. The carrier key binds the ordered signature, universe arity, context and expected type. The requested certificate supplies these statement fields. Its witness can differ from the supplied witness. The supplied witness goes into the batch with its own arena and certificate in supply order. The composed batch theorem establishes the kernel judgment for each of those inputs. [Batch import](../batch_import/README.md) [Carrier binding](../key_binding/README.md)
* For each successfully checked witness the receiver compares the supplied assumption list with the computed set in increasing order, rejecting omissions, extras, duplicates and reordering. Verus proves the successful element-wise comparison and set difference using its standard library specification for `BTreeSet<u32>`. The permission callback takes the whole matched **requested** row. The permission set may depend on earlier calls. A receipt relates this call, its position in this run, its exact argument and the returned set. The supplied row's list describes dependencies. The callback determines permission.

## Source correspondence and assumptions

`check.py` checks the working Git blobs for the receiver, the source-identity comparator and the theorem row declaration, then consumes the entire receiver body in order. It translates immutable row references to indices, singleton filtering to a scan that remembers one match and rejects a second, iterator collection to ordered loops, borrowed batch inputs to a field-preserving certificate clone plus its source-arena identity, and propagated errors to one rejection value. These translations and the Python source selector are reviewed correspondence. Verus proves a success implication for the resulting program. It does not verify the translation or exact rejection diagnostics. [Source projection](check.py) [Verification program](Roots.rs.in)

The source identity relation assumes the meaning of `CheckedMachineDeclaration::same_identity_as` at `psi/identities/declarations.rs:63`, including its nested nominal and specialization comparators. That routine compares machine/state identity, semantic declaration, ordered parameter types, callable, result type, contract and suspension/blocking flags, plus specialization details when present. Several inner comparisons use optional text equality. Only the outer receiver's explicit nonempty checks support the name-presence claims above. The callback contract records a successful call and assumes a well-formed returned set. Which grants the caller *ought* to issue is an external policy decision. [Identity comparator](../../.omega/source-rust/subsystems/compiler/psi/identities/declarations.rs)

The lower-level contracts for decoding, semantic carrier binding, kernel typing, arena interpretation and dependency computation come from the composed batch and receiver proofs. In particular, `certificate_assumption_closure` must compute the semantic dependency set of the exact decoded judgment. This theorem does not establish its Rust traversal independently or establish a language-wide interpretation of every emitted source theorem. [Dependency closure](../closure/README.md) [Receiver assumptions](../receiver/README.md)

## Running

From the proof repository root with the pinned compiler in `.omega`, run the following command. The integration entry point is `soundness.indexed_roots.check.check(verus, compiler, out)`. The runner writes the full Verus program and each verifier decision into its output directory.

```text
python -B -m soundness.indexed_roots.check --verus <path-to-verus> --out .out/indexed-roots
```

The full program must verify. Each control changes a single decision in the projected program and must cause a proof failure in its named function. They cover missing roster members, duplicate candidates, repeated use, unbounded evidence, missing names, mismatched identities or ordinals, reading a name in the wrong module, permitting open contexts, comparing a key with itself, granting the supplied row, skipping the batch, losing a source arena, and skipping closure or grant checks. The key already contains arity and context, so the open-context control removes both emptiness tests while preserving the explicit arity comparison.
