# Consistency of the dependent function fragment

For every universe level ℓ, no closed witness has type `Π (P : Strict ℓ), P`. Lean proves this for every derivation of the repository's dependent typing and equality rules. It follows that the closed certificate checker modeled by `FunctionEtaCertificate.receiveWith` always refuses a request for this type, for every attached type, witness, comparison mode and budget. Supplying an element changes the result. The same rules derive a closed identity witness of `Π (P : Strict ℓ) (p : P), P` at every scoped level. [Consistency theorems](Consistency.lean) · [Typing and equality rules](../formation_typing/DependentRules.lean) · [Modeled checker](../formation_typing/FunctionEtaCertificate.lean)

## How the proof works

1. A type denotes a partial equivalence relation on terms. Membership relates left and right realizers of that type. The model records the syntax of both type codes, so a pair of function types supplies a relation on arguments and a family of relations on results. A universe contains codes from strictly lower ranks. The interpretation of every strict type relates any two of its inhabitants. [UniverseModel.lean](UniverseModel.lean)
2. A pair of environments supplies related realizers of each contextual binding. At a dependent function type, related functions send related arguments to related results in their corresponding codomains. Type conversion preserves the relation on terms because each code has a unique interpretation across all ranks at which it is admitted. [Interpretation.lean](Interpretation.lean)
3. Induction on all sixteen constructors of `DependentRules.Derivation` proves that every typing or conversion derivation holds in every pair of related environments. Lambda and application handle dependent outputs. Strict irrelevance and function eta each preserve the relation. Choosing a fiber for each admissible argument uses Lean's classical choice. [Fundamental.lean](Fundamental.lean)
4. One strict type code has an empty relation. Applying a putative closed proof of `Π (P : Strict ℓ), P` to that code would yield an element of its empty relation. The receiver theorem composes this contradiction with the existing theorem identifying the exact caller request on success. [Consistency.lean](Consistency.lean)

## Scope

The source calculus has scoped variables, two universe kinds with level parameters, dependent products, lambdas and applications. Its ordinary equality admits compatible beta and universe-level equality. Contextual conversion additionally includes proof irrelevance and function eta. The model uses one reserved free symbol to interpret an empty strict type. Production Rust has a separate `Empty` term and an eliminator. Extending the typing interpretation to those constructors, inductives, constants and grants, and proving a single soundness theorem for the complete Rust receiver remain open. [Term grammar](../dependent/Dependent.lean) · [Rust leaf inference](../typing/README.md)

Universe separation is also proved in an open context whenever the context admits a pair of interpreting environments. Such a pair always exists for the empty context. The model inverts semantic codes for dependent products. Reflecting arbitrary such inversions back into contextual *syntactic* equality needs further metatheory.

## Verification

The formation typing runner now includes the consistency checks. To rerun them against compiled prerequisites, call `soundness.consistency.check.check(lean, out, module_dirs)` with that stage's import directories, including the stage's own output. The standalone command is `python -B -m soundness.consistency.check --lean <pinned-lean> --out <output> --module-path <prerequisite>`, repeating the last argument for each prerequisite directory.

The runner rebuilds the six modules and compares the exact Lean axiom reports. The fundamental theorem, closed consistency and receiver refusal use `propext`, `Classical.choice` and `Quot.sound`. Two deliberate changes fail their named conclusions. One claims that a universe can be classified as strict. The other checks the attached type in place of the caller's request. [Runner](check.py)

## Function types in the full contextual judgment

For closed types built from universes and arbitrarily nested nondependent function types, every contextual type conversion gives ordinary equality of the domains and codomains. Only the endpoints have this syntactic restriction. The derivation may pass through arbitrary dependent types, proof irrelevance, eta and contextual transports. The model tests each constant codomain at an argument constructed from its domain, including types in the lowest relevant universe. [Reflection theorem](ProductReflection.lean)

A term in the empty context cannot be both a type and a function, or both a type and an inhabitant of a strict proposition. This also holds in any context that admits an assignment in the model. The proof compares arbitrary typings of the same term by following a finite list of typed arguments. Applying a function adds its actual argument to the list. Opening a lambda consumes that argument in its original body. Both typings agree on whether the final type exposes a universe or a function type. [Typing separation](TypingShape.lean)

Consequently, if inversion fails for two arbitrary dependent products in such a context, the conversion derivation contains an application comparison that changes its function or its argument beyond ordinary equality. The possibility remains open. The closed simple-types theorem above discharges it for its entire grammar. [Remaining application case](TypingShape.lean)
