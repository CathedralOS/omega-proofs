# Why an unrelated opaque declaration can be removed

Lean proves that a well-typed judgment can be checked in a well-formed signature containing only its dependencies. The dependency graph starts from the term, its claimed type and every type in its local context. It follows constants to their declarations and follows each declaration through its type and optional checked definition. Restriction keeps the original declaration indices. Any opaque declaration outside this closure can be dropped. A replacement signature that agrees on the closure also preserves the judgment and its local context. The caller must establish formation of any new or changed rows to use that replacement as a well-formed signature. [Strengthening and authorization theorems](Strengthening.lean)

`worklist_authorization` connects this result to the existing theorem for a completed graph traversal. Given a well-formed ordinary signature, a well-formed local context, an independently derived typing judgment and a completed traversal, approving every opaque declaration that the traversal visits implies there exists a well-formed signature in which the same judgment holds and every opaque declaration is approved. Dropping unused rows preserves declaration formation because each retained type and definition can still be checked against its restricted preceding declarations. [Traversal theorem](../closure/Closure.lean)

## Rules and conversion

The independent calculus has context-indexed de Bruijn variables, monomorphic constants, a predicative hierarchy of universes, dependent Pi formation, annotated lambdas and application with capture-avoiding substitution into the codomain. Its syntax extends the earlier dependent model with constants. A signature maps ordinary declaration indices to a closed type and an optional body. A checked definition must check against its type in the earlier signature. An opaque declaration also needs a well-formed type.

Conversion uses a common reduct reached by forward beta or checked-definition delta steps under any constructor. A delta step reads only the definition at the constant being unfolded. The proof transports each reduction and establishes support of its result. Application can therefore reduce a synthesized type to a Pi and compare the argument's type with its domain even when neither intermediate type appears in the input syntax. No assumption restricts the original typing derivation to an approved set.

The checked example uses a type alias and a definition at that alias. Its derivation needs two opaque declarations, one through the definition's body. A third opaque declaration is absent from the restricted signature. A separate counterexample gives conversion a hypothetical rule that inspects an unrelated global row. Lean proves that differently numbered universes then become convertible in one signature and cease to be convertible after restriction, even though both endpoints have empty dependency lists. The conversion argument is therefore essential.

## Scope of the result

This establishes syntactic authorization for the stated calculus. To apply it to the full kernel, a refinement must connect successful Rust admission to independent typing and its receiver graph to these roots and edges. Production conversion also needs a support-preservation or frame theorem for its additional equalities, rules and metadata reads. The proof does not establish equivalence to arbitrary symmetric beta/delta conversion via an unproved confluence result. Polymorphic universe instantiation, strict sorts, inductives and their recursors, primitive theories and the other production constructors need corresponding rules and transport proofs. Semantic consistency or truth in a model also requires soundness of the independent calculus and an interpretation of the approved assumptions.

## Reproduce

```text
python -B -m soundness.strengthening.check --lean <lean>
```

The runner uses the repository's pinned Lean and recompiles its closure dependency. It checks the axiom reports and requires Lean to reject six independent changes that omit a declaration type, a definition body, a context, a goal, the identity of an unfolded constant, or a body edge in the traversal. Logs are written under `.out/strengthening/`. The transport proofs use `propext` and `Quot.sound`. Restriction to the mathematical reachability predicate and the resulting authorization proof additionally use `Classical.choice`.
