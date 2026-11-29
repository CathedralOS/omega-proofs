# What constructor admission establishes

When Omega’s native inductive checker accepts a mutual block, the recursor type builder receives one parsed row per constructor, in declaration order. Verus checks the row against the constructor’s original type and declared target. This supplies the provenance of the handles consumed by the recursor builder.

## The checked result

- The signature for constructor checking consists of the incoming declaration prefix followed by every family declaration in the block, in order. It retains the previous constructor and recursor metadata. The checker verifies the entire original constructor type has a sort in the empty local context with the block’s universe arity.
- The parameter loop peels the normalized type from its original root. At each step the checker obtains the expected shared parameter’s sort and checks that the actual Pi domain converts to that shared parameter type at this sort, with the retention callback constantly false. It extends the context with the shared parameter domain and continues with the original Pi codomain.
- For each field ordinal, the row preserves the actual Pi domain handle reached at that position. Its sort was inferred under the shared parameters followed by the preceding fields, and its level was at most the universe level of the constructor’s declared target family. The existing positivity proof supplies exactly one ordered recursion record for every field whose domain mentions a family in the block, including its own field ordinal, recursive target, functional binders and index expressions.
- The returned target and indices come from the final normalized result at the full parameter and field depth. The head belongs to the required target family at the identity universe arguments. The shared arguments normalize to the corresponding parameter variables. The stored indices are exactly the remaining spine in source order, with the target family’s index count. Each index is free of a syntactic occurrence of a family in this mutual block.

The main predicates are `parameter_ok`, `field_ok`, `parsed_ok` and `slot`. Their specifications independently follow successive Pi codomains from the original type. The quantified `parse_block` postcondition covers every output slot. The runner checks the call that passes those same ordered rows to `build_recursor_type`.

## Correspondence and hypotheses

The runner extracts the constructor statements and composes them with the existing source projection for `check_inductive_head`, recursive-field positivity, term traversal and application unwinding. It translates range and slice iteration to indexed loops, adds loop invariants and uses one fallible helper call for the extracted recursive field branch. The signature and context models represent ordered, immutable declaration identities and binder handles. Source checks tie context initialization, extension and signature append to the pinned Rust implementations. Errors propagate through the projected code with declaration-location formatting erased.

The [family admission proof](../index_family/) verifies the preceding family validation and ordered signature append under its primitive contracts. This constructor proof starts after family validation. It assumes the incoming prefix and family levels, index counts and shared parameters describe those already checked families. It assumes faithful arena reads and successful judgments from sort inference, conversion, normalization and universe comparison. The inherited `normal` relation describes weak-head reduction for the signature of this block. Every call to normalization, including calls inside recursive-field checks, must prove its signature equals that exact signature. A decreasing height along successful normalized Pi descent is assumed. Handles and arithmetic fit the production types, including the depth bound used by the recursive field checker. The index-spine result establishes which indices the checker stored. The [index typing proof](../index_typing/) derives their dependent types from the initial constructor sort judgment in the scoped dependent-function fragment. Its correspondence assumptions describe the remaining step to arbitrary Rust inputs.

## Run

```text
python -B -m soundness.iota_parsing.check --verus PATH_TO_PINNED_VERUS
```

The integrated entry is `check(verus, compiler, out)`. The runner preserves the generated Rust and each verifier decision. Ten single-source mutations exercise the family signature, original type, parameter context, conversion requirement and retention flag, field sort and universe bound, return target, output indices, and recursive field ordinal.
