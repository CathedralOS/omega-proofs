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

## Reading an ordinary type from its runtime handle

For a finite represented variable, monomorphic name, relevant literal universe, Pi, lambda or application, Verus proves that following the physical rows spells a particular ordinary tree exactly when the production arena witness equals the embedding of that tree. It checks the projection from the Rust term enum, the generation-checked lookup, every child position and the binder counts. Strict sorts, level expressions and names with universe arguments have separate representations. The projection returns no ordinary row for them. [Physical readback](ordinary_readback.rs.in) · [Compiled row projection](ordinary_row.rs)

Lean takes the same ordered child handles and resolves them by slot and generation in the prefix of the traversal. A parent's physical slot may be smaller than its children's. The computed graph preserves every finite ordinary reading in both directions, including shared children and variables beneath binders. The cache theorem can run the compiled scheduler rules with the actual two-coordinate keys, from an empty table through successive requests. A reader gets a judgment for the returned physical handle when the fresh writers supplied their judgments in their original contexts. The interface between Verus and Lean identifies their six ordinary constructors, integers and handle fields. A successful projected run still needs a traversal covering the subject and result and the local rule evidence that supplied each new type. [Scoped reading](../inference_cache/RuntimeTree.lean) · [Graph reconstruction](../inference_cache/RuntimeArena.lean) · [Physical typing](../inference_cache/RuntimeJudgment.lean)

The combined gate passes actual Rust handles and rows to Lean. It reads the inferred type of a polymorphic identity, checks that a reused earlier slot still denotes its new parent, and refuses the stale generation and a dangling child after slot reuse. Three Verus mutations change argument order, universe kind or declaration levels. A fourth control changes the returned handle in the Lean theorem. [Runner](runtime_check.py) · [Rust fixture](ordinary_cases.rs)

The ordinary signature is reconstructed from the runtime declaration records. Lean preserves each ordinal, kind, zero universe-parameter arity, physical type and optional body, and reads declaration types and bodies at depth zero. A successful lookup at an ordinal is equivalent to reading that physical declaration with exactly those fields. For a monomorphic constant, the physical type returned for its declaration supplies its synthesis rule. In a closed ordinary request the final theorem combines physically keyed inference, comparison at the requested type and the grant walk over the original roots. Its remaining inputs include signature formation, validated fresh writes, the completed comparison and grant walk. [Runtime declarations and authorization](../inference_cache/RuntimeSignature.lean)

A completed grant walk can now supply that authorization directly from the witness and requested-type handles. Lean proves that every finite path in the physical term and declaration tables maps to a path through the reconstructed graph with the same declaration ordinal, and conversely. The proof preserves both the physical type and the optional body of each declaration. In the public fixture Lean checks the physical walk against Rust’s reported ordinals `[0, 1, 3]`. Walking just the witness yields `[0, 1]` and walking just the requested type yields `[0, 3]`. The theorem covers projected ordinary declarations with zero universe parameters. [Physical grant paths](../inference_cache/RuntimeGrantPaths.lean)

The compiled fixture checks a definition that aliases an opaque value. The requested type reduces to the type of that value and mentions a separate opaque assumption in a discarded argument. Omega accepts the certificate and reports ordinals 0, 1 and 3. Lean reads the emitted rows and checks that the witness reaches 0 and 1, the requested type reaches 0 and 3, and their union agrees with Omega’s report. A fifth declaration stays unused. Changing the definition body to a term of the wrong type makes Omega reject the certificate. Separate controls exercise a stale body handle, an open declaration type, a nonordinary kind and a positive universe-parameter count. [Declaration fixture](ordinary_cases.rs)
