# What a carrier key’s term row identifies

Omega encodes the full carrier key with the claimed type in both root positions.
Its table assigns each child a row before emitting the parent. Verus proves a
left inverse for 23 of the 25 accepted term constructors in PSICORE format 5:
`Variable`, the four unit constructors and all 18 constructors with child
handles. The two remaining constructors carry universe-level data.

For each supported constructor, the proof starts with arbitrary constructor
fields, preceding bytes and following bytes. The producer appends exactly the
documented tag and ordered little-endian words. The receiver reads exactly that
row, reconstructs the original constructor and de Bruijn index or child fields,
and leaves the following bytes unread. A separate injectivity theorem proves
that equal row bytes imply equal tags and equal ordered word sequences.
An out-of-range index into the preceding table is refused when its four input
bytes are available. [Verus proofs](rows.rs.in) · [Source extraction](check.py)

The statement for a child handle `h` is that its decoded value is
`receiver_handles[producer_rows[h]]`. The mapping may send two distinct
producer handles to one row. Thus the result preserves child identity under
the supplied row maps and permits differences in numbering and sharing.
The full-key wrapper already replaces the original proof term with the claimed
type; this row theorem does not impose uniqueness on proofs of that type.
[Full-key wrapper](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs#L587-L601)

The checker reads the tags and field order from Omega’s encoding contract.
It extracts the selected writer and reader arms from rustc’s expansion, and
uses the shipped primitive integer operations and checked byte-range reader.
The harness specializes the encoder callback to a table, passes the decoder
closure its preceding handles explicitly, and models Rust’s slice-to-array
conversion with an ordered copy. It assumes the standard little-endian
contract of `u32::to_le_bytes` and uses Verus’s specification of
`u32::from_le_bytes`. The proof covers byte buffers whose constructed lengths
fit `usize`. [Wire contract](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#L3344-L3410)

Five mutations check that the proof distinguishes a colliding term tag,
a discarded variable index, a repeated identity endpoint, reversed dependent
function fields, and decoding every child as row zero. Full judgment identity
still requires the sort and constant codecs, the construction and interning
of the entire term table, declaration and context framing, and selection of
the roots.
