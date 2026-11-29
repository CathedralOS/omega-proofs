# The sorts of dependent functions and dependent pairs

The pinned public kernel and certificate receiver agree on the different relevance rules for Pi and Sigma. In particular, a relevant domain with a strict codomain forms a strict Pi and a relevant Sigma. Both constructors use the maximum of the two input sort levels.

| Domain sort | Codomain sort | Pi result | Sigma result |
| --- | --- | --- | --- |
| Type | Type | Type | Type |
| Type | Strict | Strict | Type |
| Strict | Type | Type | Type |
| Strict | Strict | Strict | Strict |

## Universe levels

The fixture uses `Type u` or its squash as the domain and `Type 2` or its squash as the codomain. In all eight combinations, `infer_sort` returns the symbolic syntax `Maximum(Successor(Parameter(0)), Constant(3))`. At the ground substitutions `u = 0` and `u = 5`, the kernel returns `Constant(3)` and `Constant(6)`. Both sides of the maximum can therefore determine the result.

An encoded arity-one certificate at the symbolic sort passes the public kernel after decoding. The single-proof receiver requires a closed certificate and returns `OpenContext` on this input. Changing the arity to zero under the symbolic terms returns `Kernel(UnboundLevelParameter { index: 0, arity: 0 })`.

To test the symbolic declaration through that receiver, the fixture defines a universe-polymorphic constant whose body is the Pi or Sigma. Its declared sort uses the reversed expression `max(3,u+1)`. The closed certificate instantiates that constant at a literal universe level. All 16 instances pass with an independently built request and empty grants. The receiver returns `Kernel(TypeMismatch)` for the wrong relevance, one universe level too low, or one too high. Reusing a valid certificate with a caller key for the opposite relevance returns `KernelCarrierMismatch`.

The declaration itself is checked at arbitrary `u`. Two negative annotations drop one operand of the maximum. Each would happen to fit the requested ground instance. Both are refused with `TypeMismatch` at declaration zero, as is a declaration with the wrong relevance.

## Dependent scope

Inside `Π (z : Two)`, the probe forms either `Π (X : Type 3), Squash X` or `Σ (X : Type 3), Squash X`. The receiver accepts `Strict 4` for the resulting function in the first case and `Type 4` in the second. Changing the inner reference from `X` to `z` produces `Kernel(NotASort)`. The diagnostic identifies variable one and its actual type `Two`. Changing the reference to variable two produces `Kernel(UnboundVariable { index: 2, context_depth: 2 })`.

## Dependent application

The closed function takes a bit `x` and proves `Id(Two, x, x)` by reflexivity. Its inferred type is the unreduced application `((λ i : Two, λ j : Two, Π x : Two, Id(Two, x, x)) 0) 1`. The outer application can expose its Pi only after a beta step in function position and a second step at the root. The supplied argument has inferred type `(λ j : Two, Two) 1`; this requires a separate beta conversion to match the domain. The fixture asserts both unreduced types using public `infer_type`.

For the application itself, the fixture checks that the kernel substitutes the actual argument expression into both endpoints. The closed certificate then proves `Id(Two, 0, 0)` against a request constructed in a separate arena with empty context, signature and grant set. Replacing the argument by `Two` produces `ArgumentTypeMismatch` with expected type `Two` and actual type `Type 0`. Changing the requested right endpoint to `1` rejects the original certificate with `KernelCarrierMismatch`. Submitting that changed equation with its matching request reaches the kernel and produces `TypeMismatch`.

The fixture makes 109 single-proof receiver calls across all sections. Nineteen succeed and 90 return the expected errors. This count excludes direct kernel and signature checks.

Run `python -B soundness/formation_receiver/check.py`. The integration entry is `check(compiler, out)`. It requires the clean pinned compiler, runs all-target Clippy with warnings denied, executes the fixture through `mbx` and writes the receiver log to `out/receiver.log`. These are compiled regression cases for the displayed rules.
