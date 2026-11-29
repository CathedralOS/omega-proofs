# From public conversion to the first Pi or Sigma comparison

When Omega's public conversion reaches two Pi heads or two Sigma heads, it first infers the type of the **left domain**. Verus checks that this operation follows the public operand checks, and that the driver saves both domains, both codomains, the left binder and the caller's retention policy for the next step.

The single generated module includes the [public conversion entry and head checker](../conversion_heads/README.md), its universe equality implementation, and the first binder continuation. Its `public_first` theorem takes an arbitrary original query and caller stack. If it reports a binder handoff, it establishes all of the following.

- Both original operands and both normalized operands have the requested shared type in the original context. The shared type itself has a non-strict sort.
- The left and right normalized handles come from reducing their respective original operands with the original policy. The normalized query retains the original shared type and policy.
- The normalized heads have the same binder constructor. Their actual fields provide the left domain `ld`, left codomain `lc`, right domain `rd` and right codomain `rc`.
- The next instruction is `Infer(ld)`. The driver appends exactly one `TypeSort` frame above the prior stack. That frame contains `types = (ld, rd)`, `Binders { domain: ld, codomains: (lc, rc) }` and the original policy. The first instruction runs in the outer scope.

A pair of binder operands can finish earlier through proof irrelevance or structural equality. The projection marks a shortcut on the originals and a shortcut after normalization separately. Direct head decisions and other recursive handoffs also have separate results. Once `enter_heads` actually receives two same-kind binder heads, it necessarily produces a binder request. A different pair cannot produce one. The stack postcondition concerns this first binder instruction only. Other recursive branches may run their own work in Omega.

## Source and assumptions

[The extractor](check.py) checks the project revision and source blobs, preserves ordered constructor patterns, copies the binder arm and its operands, and extracts the bodies of `terms`, `infer`, `type_comparison`, and the driver's infer-arm push and instruction assignment. The verifier compiles those operations together with the existing public entry proof. A numeric token represents policy identity, and the instrumented result carries the normalized query to expose its handles.

The public proof takes contracts for successful child typing, arena reads, meaning-preserving normalization under the indicated policy, and positive structural equality. It also inherits the bounded-level and standard-library assumptions of [head and universe comparison](../conversion_heads/README.md). The proof establishes the handoff. The [continuation proof](../binder_conversion/) handles the subsequent domain comparison and scope extension. Interpreting every Rust child result as independent declarative conversion still requires proofs for the child's typing, normalization and arena interpretation on its own fragment.

## Run

```text
python -B soundness/binder_entry/check.py --verus /path/to/verus --compiler .omega
```

The positive run reports 36 verified, zero errors. Nine controlled in-memory edits to the pinned Rust are required to fail verification. Two make public conversion check or normalize the left operand twice. The other seven reverse the domain operands, extend with the right domain, compare the left codomain twice, infer the right domain first, replace the caller's retention policy, drop the saved frame, or schedule the wrong operand in the driver. Generated Rust and verdicts go in `.out/binder-entry/`.
