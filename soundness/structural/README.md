# Structural equality of term graphs

## Public comparison under binders

A successful `TermArena::structurally_equal_shifted(source, target, n)` proves the target is the source lifted under `n` binders. At zero it proves identical trees. This holds for all finite represented pairs in the physical arena, including different sharing patterns and absent free-variable summaries. The proof uses the same capture-avoiding lift as substitution. [Lift](../ground/structural_substitution.rs.in) · [Public comparison](shifted_loop.rs.in)

The traversal records active handle pairs until their finish frames pop. Completed pairs also carry the comparison depth, because a variable may be free at one occurrence and locally bound at another. Checked addition rejects unrepresentable indices and depths. The payload comparison uses the physical sort and ordered universe-level comparators. The proof establishes the result of a successful return. [Stack invariant and tree proof](shifted_state.rs.in) · [Source projection and mutation checks](shifted.py)

Direct lambda checking now calls this traversal when comparing the supplied annotation with the expected domain. The mutual-inductive member guard uses the zero-shift result to relate the selected declaration to the canonical builder’s returned handle. The verified builder proves that all canonical outputs from the same parsed block mention the same declarations. Its recursor-member loop uses the comparison to make that sibling step available in the physical grant proof. Type preservation for the generated recursor and its reduction remains open. [Annotation check](../ground/direct_check.rs.in) · [Recursor member guard](recursor_guard.rs.in) · [Sibling step](../ground/physical_functions.rs.in)

## Internal comparison of acyclic terms

Verus checks that Omega's paired worklist terminates and returns true exactly
when both live roots unfold to the same ordered tree. The graph can share
subtrees differently on its two sides. The unfolding stores each constructor,
its non-child payload, and the ordered sequence of child trees. A separate
proof constructs an unfolding for every finite, topologically ordered graph
of valid terms. [Verus proof](dag.rs.in)

The checker reads the branch conditions, pair keys, stack operations, and return
values from the pinned `structurally_equal_dag`. It takes the concrete
`payloads_equal` arms and child fields from rustc's expansion. The independent
tree specification uses the declared constructor and field order. Constructor
equality implies equal child counts, which makes the two sides of the zip
equally long. The proof also checks that a constant's declaration and complete
ordered level vector participate in equality. [Extraction and controls](check.py)

For Omega’s six ordinary term forms, the Lean receiver compares physical rows even when the terms mention local binders. A checked postorder table gives each root a unique tree. For any two covered handles and their represented trees, the receiver returns true exactly when those trees are equal. The public fixture constructs `f x x` with different sharing on each side in a three-binding context. Rust and Lean accept the pair and refuse `f x y`. This connects the ordinary readback to the equality of unfolded trees used in the graph proof. The correspondence between the verifier tools’ representations is still part of the trusted boundary. [Exact readback theorem](../inference_cache/RuntimeCheck.lean) · [Open-variable fixture](../arena_tree/ordinary_cases.rs)

Four changed programs fail verification. One returns true for unequal handles.
One ignores the constant's level vector. One stores only the left coordinate in
the visited key. One reads the right child from the left parent. The first
changes the root conclusion, the second changes payload equality, and the
last two lose the correspondence between the pending pairs and the original
trees.

**Scope.** The proof represents live generational handles by distinct dense
indices in one immutable arena. The unfolding excludes `Dummy`, stale handles
and cycles. The graph proof assumes that live arena resolution preserves these
indices, Rust pair hashing and equality obey the standard set-key contract,
and equality tokens for sorts and universe levels match their concrete
comparators. It reads the bounded child array through an ordered vector view
and translates the reversed zipped iterator to reverse indexing. The source
check fixes the reviewed array adapter and refuses an unfamiliar loop or
iterator layout. The selection of this fast path by the typing rules and
definitional equality after reduction remain separate obligations.
