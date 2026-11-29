# Decoded certificate roots denote finite trees

On every successful run of the projected certificate parser, all declaration types, optional bodies, context entries, the witness and the expected type resolve to finite ordered syntax trees in the arena the parser built. The arena has valid slot and generation metadata and at most `u32::MAX` slots. The proof accepts arbitrary input bytes and permits sharing and repeated roots. [Parser and postconditions](parser.rs.in)

`decoded_lookup` checks the requested index against the current handle vector. `decode_rows` starts from fresh metadata and inserts each non-dummy row through the existing verified generational store. Its invariant records that every published handle has a finite tree and that every stored child comes from a strictly earlier index. The receiver reads declaration and context roots from the complete table using the same checked accessor. [Concrete tree store](../arena_tree/tree.rs.in) · [Writer and root correspondence](../key_table/README.md)

The source adapter checks the pinned Rust framing, the row tag and field schema, the fresh arena initializer and the receiver's child reader. It projects the Rust universe decoder's two loops and instantiates the verified arena with its real term constructors. The only new external function supplies the two optional cached scope summaries used during insertion. The tree and metadata result holds for every pair of summary values. Correctness of the summaries used by later checks is a separate obligation. The projection represents absent slot metadata by empty vectors while the arena is fresh. It collapses wire errors into one refusal and proves partial correctness on successful return. Ordinary library collection and allocation contracts still apply. [Source adapter](check.py) · [Framing verification](../key_framing/README.md)

The count word bounds the number of rows by `u32::MAX`. Its successful read and the wire check against remaining bytes also leave room in `usize` for the arena’s auxiliary slot. No half-capacity assumption is needed to construct the decoded arena. Memory exhaustion, machine failure and the allocation needs of subsequent canonicalization are outside the parser theorem.

For integration, replace the receiver's abstract `parse_certificate` inside its existing `verus!` block with `soundness.decoding.check.fragment(compiler)`. To run the independent controls, supply the generated concrete receiver source from the importing check.

```sh
python -B -m soundness.decoding.check --verus /path/to/verus --compiler /path/to/pinned/Omega --base /path/to/concrete_receiver.rs --out .out/decoded-arena
```

The controls return an invalid handle, select row zero for another requested index, publish a dummy term, and replace the expected root with the invalid handle. Each must invalidate its corresponding postcondition.
