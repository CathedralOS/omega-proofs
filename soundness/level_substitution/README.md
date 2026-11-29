# Universe-level cloning and substitution

Verus verifies that Omega's `Level::clone` returns the same syntax tree and that `instantiate_level` substitutes the supplied level for each parameter. Both results hold for every finite input tree. Substitution preserves constants, successor nodes and the order of both children of a maximum. If an argument is absent, it returns the first missing parameter index in left-to-right traversal order. [Traversal proof](traversal.rs.in)

The kernel shares one iterative implementation between these operations. The proof describes each pending instruction and the stack of already reconstructed values. The invariant says that finishing both stacks must give the same result as structurally mapping the original tree. A decreasing count of the work remaining proves termination and the invariant establishes that each operand pop has a value. The assertions also cover the fast paths for constant and parameter roots. [Rust source](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/term.rs#L58-L112)

The [checker](check.py) extracts the shared loop and the two real callback bodies. The Rust helper accepts `FnMut`; both shipped callbacks satisfy the stronger `Fn` interface, and the proof uses that specialization. The generic callback must accept each index and return the specified result. Verus checks that each concrete callback fulfills that contract. The extraction moves the local instruction enum to module scope and spells out the `while let` pop and exit to attach the invariant. The proof relies on the Verus models of the Rust standard library, including vectors, options, results, slice lookup and boxed allocation.

The joint check replaces the leaf typing proof's external clone contract with the verified implementation. For every argument telescope whose length fits in `u32`, the result of actual level instantiation is successful exactly when the level is in scope. Its value then equals the recursive substitution used in the leaf judgment. This discharges cloning and the single-level operation. Traversing an entire term arena to instantiate declaration types remains a separate obligation. [Leaf composition](leaf_bridge.rs.in)

Run from the repository root using the pinned Verus release.

```sh
python -B -m soundness.level_substitution.check --verus /path/to/verus
```

At Omega `67cc23a6`, the standalone traversal verified 13 obligations and the combined proof verified 35. Six mutations failed, including visiting the wrong child, reversing reconstructed children, changing a parameter into a constant during cloning, selecting the wrong argument, and reporting the wrong missing index. The generated sources and verification logs are written to `.out/level-substitution/` by default.
