# Insertion preserves the tree represented by a term handle

Inserting a non-dummy term whose children already have finite trees preserves the tree of every previously represented handle. The returned handle is newly live. Its tree has exactly the inserted constructor and payload, with each child's prior tree in its named slot and the specified binder count on that slot. This holds for both append and reuse of a vacant arena slot. A reused parent slot may have a smaller numeric index than one of its children.

## Checked contract

The Verus model instantiates the existing production arena insertion, generation-checked lookup and summary storage proofs with the Rust `Term`, `Sort` and `Level` enums in place of their abstract row token. Both coordinates of the actual handle participate in lookup. The runner checks the implementation of `subterms` from the pinned compiler's macro expansion against the 18 fieldful constructors in `term_layout!`, including every named field and binder count. All 26 term variants are accounted for. A constructor label and its ordered fields determine the logical row, including a sort's kind and level or a constant's declaration and full level vector.

A finite witness reads the row through its live handle, checks its label, and recursively reads each ordered child at a smaller depth. Verus proves that all successful witnesses for a handle have the same tree. It derives the constructor equation for **every represented handle** and rules out a self-edge. The witness may use extra depth and a shared child may occur in multiple slots.

The insertion theorem calls the checked Rust store, then uses its preservation of old rows to transport the entire old tree at the same depth. It derives a sufficient finite depth for the new parent from the old child witnesses. The empty arena satisfies the representation invariant. If all live rows are represented before a valid insertion, all live rows are represented afterwards. The verified term lookup also gives the exact non-dummy row of every represented handle. [Verus model](tree.rs.in)

## Caller obligations

The source handles must refer to the same arena. Valid metadata and representable allocation counters are the existing storage proof's preconditions. The insertion step accepts either computed scope summary as an input. The syntax proof is independent of either summary's value. Actual allocation and Verus's standard-library contracts for Rust containers remain trusted.

A raw arena can store a dummy row, and a caller can retire a row that another handle references. A live parent handle alone therefore gives no guarantee about its descendants. The theorem uses an insertion-only sequence of represented rows or a pre-existing graph with the indicated finite witnesses. It does not certify arbitrary mutation, lifetime rollback, transfer between arenas, or mathematical typing and conversion. The separate checker models can use the proved root equation and insertion result through a correspondence between their syntax representations.

## Running it

From the repository root, run:

```text
python -B -m soundness.arena_tree.check --verus PATH/TO/verus
```

The six negative controls change slot reuse, drop a constant's levels, swap two children, drop a binder, admit a dummy or admit an unrepresented child. The public Rust regression checks the original tree after an append, two edges to the same child, reuse of an earlier numeric slot, and failure to reconstruct a live parent's tree after its child is freed and replaced. [Runner](check.py) · [Public regression](cases.rs)
