# Receiving a dependent recursor type

The public receiver accepts a recursor whose recursive child takes evidence about two earlier constructor fields. It checks an equality proof stating that the recursor has the type written independently by the caller. Two further proofs compute the result of applying the recursor to closed values, one for each bit.

The test family has a uniform type parameter `A` and an index of type `A → A`. In conventional dependent type notation its constructors are:

```text
Leaf (x : A) : F A (λ t : A => x)

Step (x y : A) (p : Id A x y)
     (f : (z : Id A x y) → F A (λ t : A => x))
     : F A (λ t : A => y)
```

The induction hypothesis for `f` must take that same evidence `z` and return the motive at the index `λ t : A => x` and child `f z`. This exercises references to the outer parameter, earlier fields and the child’s own local argument. The index lambda introduces an additional binder between its body and its captured constructor field. The test writes all these dependencies with binder names.

The supplier uses the kernel’s family declaration builder. The caller constructs the family, both constructors and the universe-polymorphic recursor declaration directly in a separate arena. The caller computes the requested carrier key from its own signature and goal. Both sides share the written input family. All calls to the receiver use an empty grant set. [Compiled fixture](Probe.rs)

| Receiver check | Observed result |
|---|---|
| The generated recursor at elimination universe zero has the independently written type | Accepted. The fixture also checks exact structural agreement before encoding. |
| Change the endpoint of the earlier evidence field, change the recursive function’s domain, or exchange `x` and `y` in the hypothesis or result index | Four `ArgumentTypeMismatch` refusals. |
| Replace the recursive child `f z` in the hypothesis with `Leaf x`, which has the same index | `TypeMismatch` for the altered claim. Submitting the altered type as the registered recursor declaration gives `InvalidRecursorType`, even though the kernel confirms the altered type is well-formed. |
| Fold a `Step` whose branch calls the induction hypothesis on `p` | Both closed bit equations accepted. The opposite value gives `TypeMismatch` for each bit. |
| Use a true equation’s proof bytes with the caller’s request for its opposite | Two `KernelCarrierMismatch` refusals. |

This fixture covers one family with one recursive field, one function argument and one function-valued index. The type comparison quantifies over arbitrary fields. The two concrete computations use reflexive equality evidence and the same value for `x` and `y`. A second test gives a constructor two function-valued children. The left child stays at an earlier field's index. The right child uses its own argument as its index. The motive asks for evidence about the exact child at that index and then returns a bit. Selecting the left recursive result returns zero and selecting the right returns one. The public receiver checks both equations and refuses both opposite equations. The request and submitted proof use separate arenas. [Two-child receiver example](ordered.rs)

From the proof repository, run `python -B -m soundness.iota_formation_cases.check`. The runner requires the clean pinned compiler, runs Clippy through `mbx`, builds and runs the probe, checks all 17 receiver decisions, and saves the output in `.out/iota-formation-cases/receiver.log`. [Runner](check.py)
