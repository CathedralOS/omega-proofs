# Receiving equations for recursive computations

The compiled probe checks nine exact values produced by Omega’s native inductive recursors. It also submits an encoded, closed identity proof for each preselected value to the public certificate receiver, with an empty set of granted assumptions. The test exercises the iota rule, which computes a recursor applied to a constructor by selecting that constructor’s branch and supplying its fields and recursive results. [Compiled probe](Probe.rs)

The two mutually defined types have different result types. The recursor for `A` returns a bit. The recursor for `B` returns a pair of bits. Their six constructors distinguish these choices.

| Computation | Expected result |
| --- | --- |
| Fold either `A.first(0,1)` or `A.second(0,1)` | `0` and `1`, respectively |
| Fold `A.fromB(B.pair(1,0))` | `1`, the first bit of the other member’s recursive result |
| Fold `A.select(tag, B.pair(0,1), B.pair(1,0))` for each tag | `0` for tag zero, `1` for tag one, distinguishing the order of the two recursive-field results |
| Fold `B.branch(f)` with `f(p,q) = A.first(p,q)` | `(0,1)`, checked one projection at a time |
| Fold `B.branch(f)` with `f(p,q) = A.fromB(B.pair(q,p))` | `(1,0)`, checked one projection at a time |

The function-valued constructor field has two binders. Its branch calls the recursive hypothesis at `(0,1)` and `(1,0)`. The two functions in the table make the observed results depend separately on the first and second bound arguments. The nested function also requires recursion from `B` through `A` and back into `B`.

For each case the expected bit is fixed in the table. The probe separately normalizes the expression and inspects its returned bit constructor. The submitting arena encodes reflexivity of the proposed bit at `Id Two (computation) bit`. The caller builds the requested statement in a fresh arena and derives its key. The receiver accepts the requested true equation. Submitting the opposite equation **with its own matching request key** reaches kernel typing and returns `Kernel(TypeMismatch)`. Keeping the valid certificate and changing only the requested equation returns `KernelCarrierMismatch`.

Two additional submissions apply each recursor to a constructor value of the wrong mutual member. Both return `Kernel(ArgumentTypeMismatch)`. A second replay in an owned arena inspects both diagnostic handles, verifying that the demanded and supplied type declarations are `(A,B)` and `(B,A)`, respectively.

An indexed family tests dependence on both the index and the actual constructor value. A leaf keeps its bit index. A step always has index one and computes using its child's original index. The fold returns a proof of identity on its exact input together with the leaf's bit. The receiver accepts both the identity proof about the parent and the computed child bit. Changing the endpoint to a different constructor at the same index, or asserting the opposite child bit, produces `Kernel(TypeMismatch)`. Supplying the wrong index for the parent or child produces `Kernel(ArgumentTypeMismatch)`. Reusing the valid parent certificate for the other endpoint's request produces `KernelCarrierMismatch`. [Indexed fixture](indexed.rs)

From the proof repository root run `python -B -m soundness.iota_cases.check --out .out/iota-cases`. At Omega revision `67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd`, the probes exercise nine direct value checks and 36 public receiver decisions, including seven for the indexed family. The runner builds and lints the probes through `mbx` and writes `receiver.log`. [Runner](check.py)
