# What a direct comparison of two heads establishes

Verus checks Omega's immediate head-comparison decisions inside the public conversion entry. If that entry returns true, it has checked both original operands at the same formed type. A strict sort can establish equality by proof irrelevance. Otherwise the two operands agree in the semantic interpretation. The proof follows both the existing structural shortcuts and the new head comparisons after weak-head normalization. [Source projection](check.py) · [Head and universe rules](heads.rs.in)

Two sorts must have the same kind, relevant or strict, before the implementation compares levels. A positive level comparison proves equal values under every assignment of natural numbers to universe parameters. Two variables must have the same index. Two constants must have the same declaration index and the same number of universe arguments, and each corresponding pair of levels must compare equal. The verifier follows Rust's actual `iter`, `zip` and `all` operations, including their order and the empty-vector case. As an example, the proof refutes equality of the same declaration at `[u,v]` and `[v,u]` using the assignment `u=0, v=1`.

The equal nullary cases are `Two`, `TwoZero`, `TwoOne` and `Empty`, each compared with itself. The final unmatched arm returns false. Pair and lambda eta rules precede that arm. A pair on either side requires a Sigma shared head, even if the other side is a lambda. Otherwise a lambda on either side requires a Pi. Matching reflexivity, squash-introduction and box-introduction heads require identity, squash and box shared heads respectively. The projection follows the extra normalization at the selected retention policy. If the required constructor is absent, it returns false. If it is present, it hands off to the recursive branch. A public false answer carries the original typing judgments and witnesses showing which normalized heads reached a possible refusal.

## Scope

The universe argument uses the pinned normalizer, the Rust compiler's expanded equality derive and the standard library's ordered map comparison in this verification module. It assumes the documented map adapters, Verus's standard-library iterator contracts and that each input level's value under the all-zero assignment fits in `u64`. The positive level theorem is quantified over assignments. A false decision from the level comparator alone supplies no witness that the levels differ semantically. Sort-kind, variable-index, constant-ID, length and constructor mismatches have direct structural explanations. [Universe refinement](../levels/)

The public-entry proof retains its child typing, structural equality and normalization contracts. The two arena views must agree that each directly compared normalized handle denotes its constructor and payload, including ordered universe arguments. The extractor preserves the source's ordered constructor patterns and shared-type guards. Recursive comparisons and further errors inside those branches remain outside this proof. A structural shortcut can settle a public query before the unmatched arm is reached. [Public-entry contracts](../conversion/)

## Reproduce

```text
python -B -m soundness.conversion_heads.check --verus <verus>
```

The runner uses the pinned Omega revision, Rust and Verus, regenerates the equality derive through `mbx rustc`, and checks eight independent source changes. It also runs the kernel's public conversion test comparing a constant at `max(u,v)` and `max(v,u)`, rejecting an ill-typed operand and distinguishing two opaque declarations. Generated programs and diagnostic logs are under `.out/conversion-heads/`.
