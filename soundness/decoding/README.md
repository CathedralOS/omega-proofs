# Decoded certificate roots denote finite trees

On every successful run of the projected certificate parser, all declaration types, optional bodies, context entries, the witness and the expected type resolve to finite ordered syntax trees in the arena the parser built. The arena has valid slot and generation metadata and at most `u32::MAX` slots. The proof accepts arbitrary input bytes and permits sharing and repeated roots. [Parser and postconditions](parser.rs.in)

`decoded_lookup` checks the requested index against the current handle vector. `decode_rows` starts from fresh metadata and inserts each non-dummy row through the existing verified generational store. Its invariant records that every published handle has a finite tree and that every stored child comes from a strictly earlier index. The receiver reads declaration and context roots from the complete table using the same checked accessor. [Concrete tree store](../arena_tree/tree.rs.in) · [Writer and root correspondence](../key_table/README.md)

The source adapter checks the pinned Rust framing, the row tag and field schema, the fresh arena initializer and the receiver's child reader. It projects the Rust universe decoder's two loops and instantiates the verified arena with its real term constructors. For each inserted row the projection computes the required number of bindings and the presence of universe parameters using the live child summaries. Proving what those summaries imply about arbitrary subsequent transformations remains a separate obligation. [Summary calculations](../arena/row_summaries.rs.in) The projection represents absent slot metadata by empty vectors while the arena is fresh. It collapses wire errors into one refusal and proves partial correctness on successful return. Ordinary library collection and allocation contracts still apply. [Source adapter](check.py) · [Framing verification](../key_framing/README.md)

Every accepted input prefix determines a single structural judgment and a single end position, even if two readers allocate different slots for corresponding terms. Verus proves this for all term tags, nested universe expressions, ordered universe parameters, all four declaration kinds, the context and both root indices. The proof compares the rows in order, following each child through its own reader's table. Reading the complete input supplies the receiver with the unique meaning of the submitted bytes. This result covers the reader. For most statements the writer still needs a separate proof that it emits bytes with the intended meaning. [Physical reader and uniqueness theorem](uniqueness.rs.in)

The count word bounds the number of rows by `u32::MAX`. Its successful read and the wire check against remaining bytes also leave room in `usize` for the arena’s auxiliary slot. No half-capacity assumption is needed to construct the decoded arena. Memory exhaustion, machine failure and the allocation needs of subsequent canonicalization are outside the parser theorem.

The concrete receiver uses this parser before canonical re-encoding and the kernel call. The independent controls can also run against its generated source.

```sh
python -B -m soundness.decoding.check --verus /path/to/verus --compiler /path/to/pinned/Omega --base /path/to/concrete_receiver.rs --out .out/decoded-arena
```

The controls return an invalid handle, select row zero for another requested index, publish a dummy term, and replace the expected root with the invalid handle. Each must invalidate its corresponding postcondition.

The writer builds the term table in a separate buffer and inserts it after an 18-byte header. Given a table that already represents its terms, Verus proves its interpretation survives this move for every row format. Reading the header recovers the writer's exact universe parameter count and term count. The proof uses the same little-endian word contract as the existing row writer. It does not yet establish how the writer assigns indices or emits the final declaration list, context and roots. Two controls exchange the count for the universe arity or omit the table. [Table relocation and writer header](relocation.rs.in)
