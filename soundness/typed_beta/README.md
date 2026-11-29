# A typed beta step in the weak-head evaluator

When the evaluator follows applications down to a lambda, it applies that lambda to the innermost pending argument. Verus checks the source-linked descent, frame push and pop, fuel charge and capture-avoiding substitution in the same module as the application typing calculus. For a well-typed root redex whose contractum decodes as a Pi, the next evaluator iteration returns that exact handle. The theorem constructs the typed conversion path required by function application. Given a function at the inferred type, `expose_function_pi` transports its derivation to the domain and codomain decoded by the application checker. [Evaluator proof](evaluator.rs.in)

The frame invariant interprets the current focus together with the argument from each stored parent. It applies the innermost argument first, so the outer two frames in `((f a) b)` restore `a` and then `b`. A pushed frame saves the application parent and selects slot zero, its function. The stored parent's old function handle need not equal a later reduced focus. Replacing the focus while keeping the pending arguments describes the actual evaluator state before and after the contraction.

`observe` returns the state at the beta branch's restart of the outer loop. For every finite function spine that reaches a lambda with an argument, positive fuel guarantees the contraction takes place and consumes exactly one unit. Zero fuel returns the step-ceiling error before substitution. Termination of this part of the evaluator follows from the weight of the finite input syntax. `beta_pi` covers the complete return when there is a single root contraction to a Pi. It derives an empty remaining stack by counting head applications, then checks the Pi has no focus and the empty stack has no further frames. The latter result requires the arena to recognize a handle denoting the contractum as a Pi.

## Pending applications

With more applications pending, the body of a lambda may itself produce a function. In this case the contraction changes the function position inside the entire term. The root-only type conversion path in the application proof has no rule for that position. Lean proves `contextual_beta` for a typed reduction through any finite number of these frames. The source and target have exactly the same dependent result type. Every argument must type-check at its own Pi domain and each result type substitutes that particular argument into its codomain. Intermediate function types can reach their Pis by the typed beta conversions in the application calculus. The proof uses dependent beta preservation, the existing argument-substitution correspondence and a proof that the encoded stack obeys the evaluator's pop-last equation. A checked example computes `(λ X : Type₁, (x : X) → X) Type₀` to a Pi head. [Dependent proof](TypedBeta.lean) · [Application calculus](../application_typed/)

## Assumptions and scope

The source projection covers applications, lambdas and terminal Pi heads. It stops where a constant, recursor, projection or other eliminator could make further progress. A reported boundary says nothing about whether the full evaluator could later perform beta. The complete Pi-return result covers one contraction. Longer conversions require composition with further evaluator steps.

Typed conversion requires independent witnesses for the lambda domain's sort, the type-level body's sort beneath the binder, and the argument at the domain. The more general term-level Lean theorem requires a well-formed context, a typed body and codomain, a typed argument and typed remaining frames. The evaluator's budget is computational fuel and supplies none of these typing facts.

The arena interpretation must agree on application, lambda and Pi constructors and their children, including between evaluator and application reads of the same Pi handle. Stable allocation, the hash and vector models, and representability of the shifts used by substitution come from the existing shared proof. The sufficient `fits_spine` premise bounds substitution at any matching beta decomposition on the represented left spine. The Lean encoding still assumes the stated correspondence between scoped syntax and the arena's ordered term trees.

## Reproduction

```text
python -B -m soundness.typed_beta.check --verus <verus> --lean <lean>
```

At Omega `67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd`, Verus checks 89 obligations. Each of four changes to the evaluator fails one verification obligation. They substitute the body for the actual argument, save the child instead of the application parent, skip the fuel charge, or report a boundary at a ready redex. Lean checks seven theorems and rejects a fifth change that reverses the order of pending arguments. The runner saves the generated programs and diagnostics under `.out/typed-beta/`. [Runner](check.py)
