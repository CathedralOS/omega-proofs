# Two dependent indices at the public receiver

The compiled Omega receiver accepts four closed equations for a native family with two indices. Its second index is a proof whose type depends on the first. Its two constructors both accept a bit `b` and a witness `p : Id Two b b`, and return `F b p`. Their recursor returns zero for the first constructor and one for the second. Testing both constructors at both bit values distinguishes the constructor branch from the first index.

The supplied signature hides the entire first constructor telescope under a beta redex. It also hides the final family application of the second constructor under `(λ q : Id Two b b, F b q) p`. The fixture uses the public declaration builder to produce the canonical recursor for the explicit telescope, then supplies these beta-equivalent constructor declarations. The production signature checker has to recover those telescopes from the declarations it receives.

For each equation, a caller builds its expected carrier in a fresh arena without inspecting the submitted proof bytes. The producer separately builds a serialized certificate. The checker verifies with empty theorem grants and an empty local context. The probe independently normalizes the computed bit and obtains the sort of the equation for each candidate right-hand side.

| Change | Observed public receiver decision |
| --- | --- |
| Demand the computed branch literal | Accepted at both indices for each constructor |
| Change only the caller’s expected literal | `KernelCarrierMismatch` for all four original certificates |
| Submit reflexivity for the opposite, well-sorted equation under its matching key | `Kernel(TypeMismatch)` in all four cases |
| Give the constructor or recursor `refl zero` as the index witness for one | `Kernel(ArgumentTypeMismatch)`, with expected `Id Two one one` and actual `Id Two zero zero` |
| Supply a major of type `F one (refl one)` where `F zero (refl zero)` is requested | `Kernel(ArgumentTypeMismatch)` with those dependent family applications |
| Change the second constructor’s return argument from the field `p` to `refl zero` | `Kernel(ArgumentTypeMismatch)`; the signature checker identifies declaration 2 and reports `Id Two b b` versus `Id Two zero zero` |

The two constructor cases, both bit values and these negative controls give 16 public receiver decisions. They exercise beta exposure, native constructor admission, recursor typing, iota computation and exact-goal replay on this family. The result is a compiled regression check for these closed instances.

Run `python -B soundness/index_receiver/check.py` from the repository root. The integrated API is `check(compiler, out)`. It checks the clean pinned compiler revision, runs all-target Clippy with warnings denied and executes the probe through `mbx`. The log is written to `out/receiver.log`.
