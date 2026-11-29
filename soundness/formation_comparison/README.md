# Comparing inference, closed certificates and function eta in Lean and Omega

The executable Lean engine and the public Rust kernel agree on the complete inferred type for four binder terms and refuse three ill-typed terms. The comparison also exercises twenty-nine closed certificate decisions and fifty-four typed conversion comparisons. The dependent pair cases add one inference query for the second projection, both pair-eta directions, and comparisons that distinguish the relevant field in either mixed sort. [Pair cases](../dependent_pairs/PairExamples.lean)

Each closed certificate also runs through the checker justified by the independent semantic model. This comparison uses the same witness, attached type and caller request as the Rust test. The Lean check compares the two requested roots structurally and accepts only if the raw recursive decision verifies the witness. Rust continues to exercise its public encoded-certificate receiver. [Shared cases](Cases.lean) · [Semantic checker](../consistency/SemanticCertificate.lean)

## Inference

| Input | Observation |
| --- | --- |
| Apply `f` to the first of two type variables `a, b` | Returns `Π x : a, a` |
| Change only that operand to `b` | Returns `Π x : b, b` |
| Apply `f` to `Type 0` | Both refuse. Rust reports `ArgumentTypeMismatch`, expected `Type 0`, actual `Type 1` |
| Apply `Type 0` as the function | Both refuse. Rust identifies that function and its type `Type 1` in `NotAFunction` |
| Infer `λ X : Type 1, λ x : X, x` | Returns `Π X : Type 1, Π x : X, X` |
| Infer `Π x : Strict u, Type 2` at universe arity one | Returns the exact tree `Type(max(succ(u), 3))` |
| Infer the same Pi at universe arity zero | Both refuse. Rust reports `UnboundLevelParameter { index: 0, arity: 0 }` |

The declared type of `f` needs a beta contraction in function position, followed by a root contraction, to expose `Π X : Type 0, Π x : X, X`. Both operand variables have declared type `(λ X : Type 1, X) (Type 0)`, requiring a separate contraction during conversion. The two resulting Pi trees distinguish substitution of each actual operand and its shift across the result binder.

`Cases.lean` creates the terms with Lean's scope-indexed constructors, checks each binding in its preceding context, runs `Ordinary.engine` with `ConversionDecision.decision`, and checks each observation against an independently specified result. It writes the complete context in declaration order, universe arity, input term and observation. For refusals the engine returns `none`; the fixture supplies the expected Rust diagnostic and its operands.

`Compare.rs` reads those same rows into a fresh arena per case. It checks the decoded syntax against the input, checks each binding with public `infer_sort`, calls public `infer_type`, and serializes the exact result tree or error operands. One additional control retains the first query, Pi constructor and domain, and changes only the expected codomain's variable. The Rust comparison rejects it. The seven queries give regression evidence. The Lean limits on recursive observations and beta contractions and Rust’s default budget are separate; this fixture compares completed decisions.

## Closed certificates

Lean runs `Certificate.receive` on three separate closed terms: the caller’s request, the certificate’s attached type, and its witness. Rust imports the request into a separate caller arena to construct its carrier key. It imports the witness and attached type into the producer arena, encodes the certificate and calls public `verify_mathematical_proof_actual` with an empty grant set. All five cases have empty local context, empty signature and zero universe arity.

| Change | Public receiver decision |
| --- | --- |
| Submit the polymorphic identity against its independently supplied identity type | Accepts |
| Keep the identity certificate and change only the request to `Π X : Type 1, X` | Refuses with `KernelCarrierMismatch` |
| Attach that changed type to the same witness and request it | Refuses with `Kernel(TypeMismatch)`. Under `X` the body has type `Π x : X, X`; the request requires `X` |
| Use the identity at `Type 0` with the well-typed domain annotation `(λ _ : Type 1, Type 0) (Type 0)` | Accepts |
| Change only the annotation’s internal binder from `Type 1` to `Type 0` | Refuses with `Kernel(ArgumentTypeMismatch)`, expected `Type 0`, actual `Type 1` |

Lean and Rust separately check that both annotations reduce to the requested domain `Type 0`. The difference is whether the discarded operand type-checks. The Lean model reports acceptance or refusal. For both Rust kernel errors, the fixture also decodes the submitted bytes and reruns the public kernel verifier to examine the expected and actual types in the arena that owns them.

## Function eta

The conversion queries use two distinct local functions `f, g : Π X : Type 1, Π x : X, X`. Eta expansion adds two binders, giving `λ X, λ x, f X x`. The result type depends on the newly bound type `X`. Under both binders, variable three denotes `f`, while the adjacent variable two denotes `g`.

| Comparison | Public Rust result |
| --- | --- |
| `f` and its full eta expansion, in both orientations | `Ok(true)` |
| `f` and the expansion of `g`, in both orientations | `Ok(false)` |
| `λ X, f X` and the full expansion of `f` | `Ok(true)` |
| Put `Type 0` in place of either operand | `TypeMismatch`, expected the shared dependent Pi, actual `Type 1` |

The Lean fixture calls `FunctionEta.publicCompare` on each pair. It also runs `Certificate.checkType` on the operands individually, since `publicCompare` represents both an unequal comparison and a failed typing check by `none`. The Rust fixture imports the same context, left operand, right operand and shared type, then calls public `convertible` directly. It checks the full expected and actual types for both errors.

## A closed certificate requiring eta inside a type

Take `U = Type 0` and `D = Π (_ : U), U`. The witness `λ (F : D → U) (f g : D) (p : F f), p` returns the supplied evidence. Its requested result is `F (λ x, f x)`. Checking the witness at this result requires comparing the arguments of `F` by function eta.

The fixture holds the signature, context, universe arity and grant set empty. The same witness serves all three public receiver queries. The original statement passes. Changing only the caller’s request to `F (λ x, g x)` yields `KernelCarrierMismatch`. Attaching that new statement to the witness as well yields `Kernel(TypeMismatch)`, with expected type `F (λ x, g x)` and actual type `F f`. The beta-only Lean checker accepts the direct result `F f` and rejects the valid eta-expanded result. These controls keep the telescope and witness fixed.

## A closed certificate requiring strict proof irrelevance

For a family `F : P → Type 0`, evidence `w : F p` is checked against `F q`. Only the sort of `P` changes between the first two cases. With `P : Strict 0`, both receivers accept. With `P : Type 0`, the public Rust receiver reports `TypeMismatch` with expected type `F q` and actual type `F p`. It reports the same mismatch if `P` is relevant and `F` returns a strict type. These cases distinguish irrelevance of the arguments `p` and `q` from strictness of the family result.

Changing only the caller's request to `F p` gives `KernelCarrierMismatch` for the unchanged strict certificate. An annotation `F F` also fails with strict `P`. Its argument must have type `P` but has type `Π (_ : P), Type 0`. A control keeps the error class and swaps its expected and actual types. The receiver comparison must detect the swap. Lean checks all five caller statements for formation and runs the strict-aware closed receiver on the same term rows as Rust.

## Applications whose function heads differ

In the first four comparisons, `p` and `q` inhabit the same strict type. Applying either function `h` or `k` to a proof returns a fixed function type that reduces to `Type 0 → Type 0`. The public kernel compares `(h p) a` with `(h q) ((λ z, z) a)` in both orientations and returns `Ok(true)`. Keeping the same typed structure and replacing the right leaf `a` by `b`, or the right head `h` by `k`, returns `Ok(false)` in each case.

The fifth comparison gives `h` type `Π x : P, Π y : F x, Type 0`. It compares `(h p) a` with `(h ((λ z : P, z) p)) a` for `a : F p`. The intermediate function domains are `F p` and `F ((λ z : P, z) p)`. The public kernel infers structurally different function types, infers exactly `Type 0` for both complete applications, and returns `Ok(true)`.

In all five cases the harness checks that the two outer function heads are syntactically different application nodes. For the three successful comparisons, `FunctionEta.publicRechecks` counts extra right-function type checks in the Lean comparison after operand admission. The fixture requires zero. The public Rust comparison exposes its verdict only.

## Conversion with different dependent argument types

Let `P : Strict 0`, `p q : P`, and `h : Π (e : P), Π (_ : F e), Type 0`. The two outer arguments have different declared types, `x : F p` and `y : F q`. Both complete applications, `(h p) x` and `(h q) y`, infer exactly `Type 0`.

| Family declaration | Public conversion of the applications in both directions | Public conversion of `x` with `y` at either fiber |
| --- | --- | --- |
| `F : P → Strict 0` | `Ok(true)` | `Ok(true)` |
| `F : P → Type 0` | `Ok(false)` | `Ok(false)` |

In both rows Rust finds `F p` and `F q` convertible, and public `check_type` accepts each variable at each of those types. The relevant case therefore completes with an unequal comparison. Lean independently checks the formation of both contexts and the exact types of all four input terms. For each row, Lean checks the neutral application rule directly with `NeutralConversion.spineCompare` and then the public entry with `NeutralConversion.publicCompare` in both orientations. Both accept the strict comparison and refuse the relevant one.

The closed certificate binds that entire context and then takes evidence `t : (h p) x`. Its witness returns `t` at the requested type `(h q) y`. Both the proof and the caller have empty signatures, empty local contexts, zero universe arity, and empty grants. The fixture closes each dependent domain in its original scope. Lean checks that the witness infers exactly the direct statement ending in `(h p) x` and that the requested statement has a sort.

With strict fibers the encoded certificate passes the public Rust receiver. Changing only the result sort of `F` to `Type 0` gives `Kernel(TypeMismatch)` under the eight binders: the requested type is `(h q) y` and the witness has type `(h p) x`. Reusing the strict certificate with a caller key for the direct statement gives `KernelCarrierMismatch`. The closed Lean receiver, `FunctionEtaCertificate.receive`, reaches the same three decisions on the identical request, attached type, and witness.

## A strict domain and an unrelated argument type

Take independent variables `P : Strict 0`, `Q : Type 0`, inhabitants `x : P`, `y : Q`, and functions `f : P → Type 0`, `g : Q → Type 0`. Public conversion of `x` and `y` at `P` reports `TypeMismatch` with expected `P` and actual `Q`, in either operand order. At `Q`, comparing `y` to `x` reports the reversed types. The fixture separately checks which operand was well typed in each query.

Both applications `f x` and `g y` have type `Type 0`. Public conversion between them returns `Ok(false)` in both orientations. Lean checks both operands at the shared result type and refuses equality. These results distinguish a failed caller-supplied typing obligation from two well-typed unequal applications.

In the pinned Rust scheduler, `Operation::CheckConversion` checks both caller operands before entering comparison. Internal `Operation::Convert` checks the shared sort. When the left application domain is strict, `SharedSort` can complete the argument comparison even though the right argument was originally typed at another domain. `FunctionType` also schedules comparison of the function heads, and `ThenCompare` requires that comparison to succeed for the parent to accept. Here the heads are the distinct local variables `f` and `g`. The public API exposes the complete comparison verdict; the order of the internal steps comes from the implementation.

## Source-derived receiver and comparison traces

The five identity and annotation certificates and the five strict-family certificates also run through `FunctionEtaCertificate.receiveWith .projected`. This mode requires the source-derived comparison for the final type. It accepts the identity, the well-typed beta annotation, and the strict family transport from `F p` to `F q`. It rejects the changed caller keys, the false or ill-formed certificates, and both relevant-domain family twins. The three closed cross-fiber rows also run in projected mode, accepting the strict certificate and refusing the relevant twin and changed caller key. In the open context and again beneath the closed witness’s evidence binder, the exact accepted strict trace has no proof from `analyze.covered`. Calling `replayApplications` directly on that same trace succeeds in both contexts.

Two additional Lean checks inspect the constructor tree returned by `RecursiveDecision.acceptedTrace`. In the comparison of `h p p` with `h q q`, the tree contains a strict argument at each application depth and ends at the identical function head. All eleven reduction units remain. In the second tree a beta-redex appears at a relevant outer argument and the function child compares a strict inner argument. Ten units remain. These checks distinguish which child used beta and which child used proof irrelevance.

## A function type exposed by choosing a family

Give `h` the type `Π (K : P → Type 1) (r : P), K r`. Choose `K = λ r, Π (_ : G r), Type 0` for a family `G` on the strict type `P`. The two operands are `((h K) p) x` and `((h ((λ z, z) K)) q) y`, where `x : G p` and `y : G q`. Public Rust inference and Lean both assign each entire operand exactly `Type 0`. Before head reduction the remaining function types are `K p` and `((λ z, z) K) q`. They expose different domains, `G p` and `G q`. Lean proves formation and both operand typings in either context, and its head evaluator exposes the Pis in one and two contractions respectively.

| Sort of each fiber | Operand order | Rust public conversion | Lean raw and projected decisions | Lean budget left out of 256 |
| --- | --- | --- | --- | --- |
| Strict | Written order | `Ok(true)` | Equal, trace replay succeeds | 254 |
| Strict | Reversed | `Ok(true)` | Equal, trace replay succeeds | 253 |
| Relevant | Written order | `Ok(false)` | Unequal, no accepted trace | 255 |
| Relevant | Reversed | `Ok(false)` | Unequal, no accepted trace | 254 |

Both accepted traces require `replayApplications`; `analyze.covered` supplies no proof for either. The table records the Lean evaluator’s budget only.

The closed certificate binds the same seven variables and then evidence `t` at the left operand. The witness returns `t` at the requested right operand. The projected Lean receiver and the public Rust receiver accept the strict instance. Changing only the sort of the family `G` rejects the relevant twin. The Rust verifier reports `TypeMismatch` with the shifted right application as expected and the shifted left application as actual.

## Eta in the source-derived receiver

The fixture runs `receiveWith .projected` for the closed proof from `F f` to `F (λ x, f x)`, its changed caller key and the matching false goal using `g`. This mode requires the source-derived comparator to supply the equality for the positive certificate.

For a single lambda, the accepted trace records which side was the lambda and then compares its body first. With a double eta expansion, the child of either outer orientation therefore uses the left-lambda rule. For two lambdas the trace instead enters the both-lambda branch. Comparing a partial expansion to a full expansion uses right eta inside that branch, and reversing the operands uses left eta. Comparisons against the expansion of a neighboring function return a completed false decision.

For the dependent nested case take `u, v : Π A : Type 0, A → A` and `h : Π A : Type 0, (A → A) → Type 0`. Compare `h X (u X)` with `h X (λ x : X, u X x)`. The trace must use eta in the argument child of the outer application and identify the common function child `h X`. The public Rust comparison accepts both orientations and reports unequal when only the expanded function changes to `v X`. A closed witness returning evidence at the first type also checks at the expanded type. Substituting `v X` in its requested result produces `Kernel(TypeMismatch)` with the changed result as expected and the original as actual. Both certificates use independently imported caller keys, empty signatures and empty grants.

For a direct check of replay beneath a lambda, compare `λ (z : G p), (h p) z` and `λ (_ : G p), (h q) y` with `y : G q`. The first body uses the new variable; the second uses a variable from the outer context. With strict fibers, both orientations produce an accepted two-lambda trace. Neither the body nor its parent has evidence from `analyze.covered`. Calling `replayApplications` on the whole trace succeeds, the projected judge returns a proof, and public Rust returns `Ok(true)`. Switching only the result sort of `G` to `Type 0` yields a completed unequal decision in Lean and `Ok(false)` in Rust in both orientations.

## Eta between arguments with different dependent function types

Let `P : Strict 0`, `p q : P`, `Z : Type 0`, and `F : P → Type 0`. Here the fibers `F p` and `F q` are relevant. Give `k` and a distinct `k′` type `Π r : P, Z → F r`, and give `h` type `Π r : P, (Z → F r) → Type 0`. Compare `(h p) (λ z : Z, (k p) z)` with `(h q) (k q)`. The lambda has type `Z → F p`; its counterpart has type `Z → F q`. Public Rust checks that the two inferred type trees differ structurally and are convertible. The Lean fixture verifies both inferred type trees by computation.

In both orders Rust returns equal, and Lean replays the accepted trace with all 256 units of fuel remaining. The positive cases require replay because `analyze.covered` supplies no equality for either trace. Replacing only the right-hand `k` with `k′` leaves its type unchanged and yields unequal in both orders. A separate closed witness returns evidence at the original left application and requests the right application as its conclusion. The projected Lean receiver accepts the matching function and rejects the twin. Public Rust accepts the matching function and reports `Kernel(TypeMismatch)` with the changed goal as expected and the original left-hand type as actual for the `k′` twin.

A second pair gives the arrows the written domain `D r = (λ (_ : P), Z) r`. The fixture checks that Rust infers the distinct syntax `D p` and `D q` and that each reduces to `Z`. Both public Rust comparisons return equal. In both orders the projected Lean judge replays the accepted trace without simple coverage and returns a proof with all 256 units of comparison fuel remaining.

A third pair uses a strict family `G : P → Strict 0` and functions `k k′ : Π r : P, G r → Type 0`. In `(h p) (λ z : G p, (k p) z)` versus `(h q) (k q)`, the bound variable has type `G p` and the other function expects `G q`. These types are applications headed by a variable, so reducing their heads preserves their distinct indices. The fixture checks both inferred arrows and asks the projected judge for an equality proof in each order. Replacing `k` with `k′` must give inequality in both orders. The closed witness returns evidence at the left application under a caller request for the right application. Rust accepts that witness and reports `Kernel(TypeMismatch)` for the changed function with both error operands checked.

The final two groups vary one sort in that initial context. With `G : P → Type 0` and `P : Strict 0`, the proof still passes in both orders. Its trace records structural equality for the fresh variable from the relevant fiber and strict proof irrelevance for the indices in the two applications of `h` and `k`. The closed witness also passes. With `P : Type 0` and `G : P → Strict 0`, the distinct arguments `p` and `q` have a relevant type. The comparison of `G p` with `G q` returns false. The full comparison returns false in both orders, and the closed witness fails with the right-hand goal as expected and the left-hand witness result as actual. The runner checks that the same input change accounts for every Lean and Rust observation.

Both halves of the function type can depend on the strict proof index. Take `G : P → Strict 0`, `F : P → Type 0` and `k : Π r : P, G r → F r`. At the left application the argument has type `G p → F p`; at the right it has type `G q → F q`. Both engines check the exact inferred arrows. The suite compares the lambda and the neutral function in both orders and also closes each direction as a separate certificate. Exchanging their order changes the required result of the comparison under the binder from `F p` to `F q`. The projected Lean receiver and public Rust receiver accept both closed directions. Replacing `k` with a second function of the same type makes both open orders unequal. Rust reports `Kernel(TypeMismatch)` for the matching false certificate, and the projected Lean receiver rejects it.

The integration entry is `check(lean, compiler, out, substitution, index_typing, levels, formation_typing)`, after the formation typing suite. It checks the tool pins, runs Lean with warnings as errors, builds and lints through `mbx`, and writes `observations.tsv`, `rust.log`, and the changed-codomain and swapped-operands controls to the output directory.
