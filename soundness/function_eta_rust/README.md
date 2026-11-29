# Function eta comparison in the Rust driver

When conversion reaches two lambda heads, the kernel exposes the shared function type, enters its domain, and compares the bodies at its codomain. With one lambda, it lifts the opposite operand into the extended context and applies it to the new variable. The comparison always puts the lambda body on the left, including when the lambda was originally on the right.

The Verus projection preserves the complete order of the `enter_heads` match patterns. A pair opposite a lambda takes an earlier pair arm. For the two-lambda arm and both orientations of the single-lambda arm, the proof checks the following behavior.

- The shared type is normalized with the caller's signature and retention policy. If it exposes a Pi, the kernel pushes its domain onto the caller's exact binding prefix and issues a nested comparison at its codomain with the same policy. A successful normalization that exposes a different head returns false.
- Two lambdas pass their left and right bodies in order. A single lambda passes its body and a fresh application. The function of that application is the opposite whole term shifted by one from cutoff zero. Its argument is variable zero.
- On successful child completion, the driver returns the child's exact boolean decision. Popping the saved conversion scope restores the original bindings, signature, universe arity, and pending-frame prefix. The theorem allows either child decision and arbitrary pre-existing bindings and frames.

**Proof boundary.** This is a theorem about dispatch, the requested judgment, and scope restoration. The shift contract relates its input and output handles; the independently checked remapping worklist supplies separate evidence about how a shift traverses syntax. The live-arena interpretation, child conversion decision, and normalization under the supplied retention policy are contracts. Relating the right-lambda orientation to the original term order additionally requires symmetry of semantic equality. The theorem starts at the normalized heads, after any earlier structural-equality and strict-sort shortcuts. Errors propagate without a successful comparison result.

The combined verification replaces the eta frame's shift contract with a call to the verified Rust shift worklist. It proves that the shifted handle denotes a capture-avoiding lift by one at cutoff zero, assuming the arena's term interpretation, binding counts and representable index bounds. Dropping the cutoff increase beneath a binder fails the combined verification. Lean separately proves that this tree operation denotes exactly the weakened scoped function applied to variable zero. The interpretation of live handles across the two languages still needs to agree. [Shift worklist](../term_shift/) · [Scoped weakening theorem](../formation_typing/EtaShift.lean)

The runner pins the Rust source blobs, reads the query builders and frame bodies, and projects unrelated match arms to a distinct result. It uses Verus vector operations for bindings and pending frames. The retention policy, signature identity and non-lambda payloads are abstract tokens.

## Run

```text
python -B -m soundness.function_eta_rust.check --verus PATH_TO_PINNED_VERUS
```

The entry point is `check(verus, compiler, out)`. The runner preserves the generated Rust and verifier output for both proofs, the 13 rejected frame mutations and the rejected shift-worklist mutation. The frame controls cover operand order, orientation, shift arguments, child type, retention, wrong shared head, binder restoration and pair priority.
