# Universe instantiation in the type of a global constant

When a global constant supplies its declared number of universe arguments and every argument is in scope, the kernel can infer its type exactly when every universe parameter in the declaration's type has an argument. On success it returns the original type with each formal replaced by its corresponding actual. An argument containing a parameter of the caller remains open. This is simultaneous substitution.

The Verus proof composes the actual global typing branch with the term worklist and the level worklist. Its input is a live acyclic term graph with the arena representation described below. A malformed declared type containing an unsupplied formal returns `UnboundLevelParameter` with an index outside the declared arity and that arity. A supplied argument outside the caller's scope is rejected earlier with the caller's arity. The public regression checks the exact index for each of these distinct failures.

## What the proof checks

- The constructor model includes all 26 term variants. It labels every compound term with its constructor and records each named child in the order and with the binder count in the pinned `term_layout!` table. A bound term variable retains its index. A sort retains its strict or relevant kind. A global retains its declaration and the length, order and exact substituted syntax of its universe arguments.
- An insertion computes the level-parameter flag from the sort, the global's complete argument vector, or the flags of its children. The proof establishes that a stored false flag implies the entire term is closed at universe arity zero. It proves this invariant for the empty flag map and for updates, including when missing metadata suppresses the new entry. The worklist may skip a subtree only after a successful false lookup. For a closed tree the proof derives that substitution returns the identical syntax for every argument vector.
- The source worklist memoizes handles, schedules children, restores them to their ordered slots, and returns the original row or rebuilds it when a child changes. The verifier checks the macro-expanded `with_children` on each fieldful constructor. Rebuilding preserves the constructor, binder counts and output child order. A structural weight on the finite unfolded syntax proves the processing stack decreases. The same subtree can occur repeatedly.
- The sort and constant leaf branches call the checked iterative level mapper. Its recursive specification preserves both branches of each universe maximum, successor nesting and parameter positions. The typing rule checks the declaration index, exact arity and caller scope before invoking this term substitution. The combined theorem states success and failure as well as exact returned syntax.

## Source correspondence and limits

The runner checks the local compiler pin, the reviewed term and substitution blobs, and the clean typing and signature sources. It extracts the worklist via the existing remapping proof and the actual declarations and typing body via the leaf-typing proof. It specializes the generic worklist to `Remapping::Levels`. Iterator folds over levels are projected to equivalent in-order, short-circuiting indexed loops. The published Rust example exercises both iterators through the real kernel. The verifier sees the success and failure arms of Rust's `Result::map_err` explicitly.

The graph snapshot assigns each live handle its stored row and finite unfolded syntax. Reading that row, obtaining its ordered slots, publishing a row through insertion and reading its generation-checked flag are storage interfaces. The worklist assumes these observations agree throughout the call, including newly inserted rows. The separate arena proof verifies generation and metadata storage. Here the flag contents, termination rank and child rebuilder have proofs. This theorem does not establish correct behavior for stale handles or resource exhaustion. The global-constant typing rule supplies at most `u32::MAX` arguments because it first checks equality with the declaration's `u32` arity. Type conversion and compound typing rules are separate obligations.

From the proof repository, run:

```text
python -B -m soundness.term_levels.check --verus PATH/TO/verus
```

The runner checks the joined model, runs targeted mutations and compiles a public regression through `mbx`. The regression uses a shared declared type containing relevant and strict sorts, a constant with three distinct levels, a binder and a closed variable. It checks the exact resulting rows and exercises both invalid-parameter paths.
