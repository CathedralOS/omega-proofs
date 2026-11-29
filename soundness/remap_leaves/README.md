# Variable remapping under binders

Verus checks what Omega does with each variable during shifting and single-binder substitution. Lean proves that these de Bruijn equations implement capture-free substitution in the [dependent calculus](../dependent/README.md), including the dependent result type of a beta redex.

| Operation on index `i` at cutoff `d` | Result |
| --- | --- |
| Shift by `k` | Reuse the handle below the cutoff. Otherwise insert variable `i + k`. |
| Substitute argument `a`, with `i < d` | Reuse the original handle. |
| Substitute with `i = d` | Call `shift(arena, a, 0, d)` and return its handle. This lifts the open argument through the intervening binders. |
| Substitute with `i > d` | Insert variable `i − 1`. |

The Rust proof extracts the variable arms and fallback of `Remapping::leaf` for these two modes and the complete `child_scope` body. It checks both the precise calls and the denotation of the returned handle in a modeled arena. For shifting and substitution, a child adding `b` binders receives cutoff `d + b`. Universe instantiation and declaration relocation return child scope zero. The checker also reads the production binder labels for Pi, lambda and application. [Extraction](check.py) · [Verus proof](variables.rs.in)

The Rust proof requires `i + k ≤ u32::MAX` when visiting a variable at or above the shift cutoff and `d + b ≤ u32::MAX` when traversing a binder-sensitive edge. The shipped code uses `checked_add(...).expect(...)` for both operations. Exceeding these bounds on an executed path panics at that operation. Decrementing above the cutoff is always safe. A substitution's nested shift can encounter its own index or depth overflow. These are local conditions; the proof does not infer a bound for every reachable arena or promise a structured error on overflow.

In Lean, `erase_plug` proves equality of two actual functions: erasing substitution on intrinsically scoped terms yields the same raw tree as the cutoff algorithm. `raw_beta_preservation` applies the result to both body and codomain, then uses the independently proved dependent typing theorem. An open-argument example checks that a free variable moved under a lambda stays free. The four general theorems report `propext` and `Quot.sound`. The example reports no axioms. [Lean proof](Variables.lean)

The arena in the Verus proof represents an input leaf and records every call to insertion or recursive shift. Its mathematical view gives insertion the meaning of its new variable and interprets the nested shift by the recursively defined shift operation. Thus the extracted branch proof supplies the variable case of the worklist's result contract **provided** production lookup, insertion and the nested shift realize those meanings. The complete heap and recursive call are still separate implementation obligations. The Verus and Lean definitions of the raw equations are independently written. The Lean erasure theorem itself covers the Pi, lambda, application, variable and universe fragment.

Run from the repository root with its pinned Lean and Verus.

```sh
python -B -m soundness.remap_leaves.check --lean /path/to/lean --verus /path/to/verus
```

At Omega `67cc23a6`, Verus verified nine obligations. Seven Rust mutations failed, including using the wrong argument or lift, losing a binder and removing either overflow premise. An eighth mutation removed lifting in the Lean substitution and failed on the open-argument example. The runner retains generated source, compiled dependency and reports under `.out/remap-leaves/`.
