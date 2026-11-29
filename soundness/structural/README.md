# Structural equality of term graphs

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
