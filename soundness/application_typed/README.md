# Both application checks construct a dependent typing derivation

When either application continuation succeeds, Verus proves a typing judgment for the original application at the exact syntax denoted by the returned handle. It also identifies the function's inferred type, the Pi head reached from it, and the fact that the result is substitution of the original argument into that Pi's own codomain. The continuations, both calls to the verified substitution and shift worklists, and the independent typing rules run in one verification module with a shared interpretation of term handles. [Composition](check.py) · [Typing derivations](calculus.rs.in)

The ordinary route infers the argument's type and establishes the sort of the domain. A successful comparison at that universe supplies a path between the two types. Each path link is a typed beta contraction or expansion. The proof constructs a conversion derivation for every link, then constructs the application derivation. The same argument transports the function from its inferred type to the normalized Pi head. Identity paths cover unchanged heads. Successful head normalization need only supply the steps in the supported fragment. The proof no longer assumes that normalization preserves literal syntax.

The pair route takes the component judgments from the child check. For a pair checked at a dependent Sigma it needs the two formation premises, the first component at the domain, the second at the family instantiated with the first component, and a conversion path from that Sigma to the requested domain. From these witnesses the proof constructs the Sigma introduction derivation and transports it before applying the function. An independent example builds the pair `(Type₁, Type₀)` at `Σ X : Type₂, X`. Its second component must have the type supplied by its first. The child dispatch that produces the component judgments remains an obligation.

Lean independently constructs the application rule over the published dependent calculus. It derives transport from `HasType.convDown` and `HasType.convUp`, even for a sequence of steps. The two Lean theorems produce the exact scoped type `plug a B` and show that its encoding equals the returned replacement tree, using the substitution theorem `encoded_plug`. The Lean calculus covers the Pi, variable, universe, lambda and application fragment. Dependent pairs are covered by the Verus calculus. [Lean theorem](Application.lean) · [Substitution bridge](../term_substitution/)

## Premises and remaining scope

The theorem concerns successful returns. It assumes sound child inference, the stated evidence from checking pair components, and typed paths for normalization and successful comparison in this fragment. It does not prove that every production comparison yields such a path. Unfolding constants, comparison under arbitrary constructors, strict and proof-irrelevant universes, and other production rules need additional conversion lemmas. The Verus calculus represents one hierarchy of relevant universes by natural levels and forms the maximum level for Pi and Sigma. The correspondence with the typed rules for this hierarchy is a mathematical interpretation, with separate Verus and Lean checks.

The arena must decode constructor identities, ordered children, binder counts, and sort levels consistently across the two projections. The substitution theorem's stable arena and storage assumptions apply throughout. Its arithmetic bound must hold at the selected function codomain for the actual argument. The child context and its interpretation remain fixed. The proof does not establish termination of the entire scheduler or independently validate the child cache. [Application projection](../application/) · [Shift and storage premises](../term_shift/)

## Reproduction

```text
python -B -m soundness.application_typed.check --verus <verus> --lean <lean>
```

At Omega `67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd`, Verus verifies 71 obligations. Five independent mutations change the substituted argument in each continuation, skip the ordinary comparison failure, remove a typing premise for beta conversion, or check the second component against the wrong Sigma instance. The Lean runner also rechecks the substitutions and their binder and capture controls. Logs are written under `.out/application-typed/`.
