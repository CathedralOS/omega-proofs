# Comparing inference and closed certificates in Lean and Omega

The executable Lean engine and the public Rust kernel agree on the complete inferred type for four binder terms and refuse three ill-typed terms. The two receivers also agree on five closed certificate decisions. All cases use the common syntax of variables, universes, dependent functions, lambdas and application.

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

The integration entry is `check(lean, compiler, out, substitution, index_typing, levels, formation_typing)`, after the formation typing suite. It checks the tool pins, runs Lean with warnings as errors, builds and lints through `mbx`, and writes `observations.tsv`, `rust.log`, and the changed-codomain control to the output directory.
