# Dependent function application

When the kernel infers a type for `f(a)` through the application continuations, the function's inferred type must reduce to a dependent function type `Π (x : A), B`. Verus proves that the continuations establish the typing premises for `f` and `a` at that function type and domain. The returned type comes from substituting the original `a` into that function's own `B`. The proof assumes the child judgments and the meanings of normalization, conversion and substitution described below.

The function type can depend on its input. For example, the function sending each Boolean to its proof of reflexivity returns a proof of `zero = zero` at zero and a proof of `one = one` at one. The public Rust client constructs those expected types independently. It repeats the check with the two ordered pairs `(zero, one)` and `(one, zero)`. It also checks that a wrong ordinary argument, a wrong pair component and an application of a nonfunction each produce the corresponding kernel error.

## What the production source contributes

`check.py` reads the pinned Omega checkout and checks the committed and working-tree Git blob identities for `typing.rs`. It takes the bodies of the `Term::Apply` inference branch, the five continuations `ApplyFunction`, `ApplyPair`, `ApplyArgument`, `ApplyDomain`, and `Compared::Argument`, and the functions `inferred_sort` and `Query::ordinary`. It also checks how the dispatcher selects the result kinds for those continuations.

- Both paths infer the function and weak-head normalize its inferred type. The Pi node supplies the two handles that the proof records as domain and codomain. A non-Pi head returns `NotAFunction`.
- A syntactic pair goes through `Check { term: argument, expected: domain }`. Its continuation consumes a checked result before substituting the pair into the codomain.
- For every other argument the kernel infers the argument's type, then infers and recovers the sort of the domain. It compares the argument's inferred type with the domain at that sort. A false comparison returns `ArgumentTypeMismatch`. A true comparison allows substitution into the codomain.

The extractor unfolds this finite part of the scheduler. It replaces the suspension at each selected child operation and the subsequent pop of the parent's frame with one abstract child call and an explicit match on that frame. It copies the fields, queued operations, result consumers, failure guards and substitutions from the selected bodies. The ordinary comparison's expand-all callback is represented by a Boolean policy tag. The generated `application.rs` is saved alongside the verifier logs.

The postcondition supplies explicit witnesses for the inferred function type, its normalized head, the exact domain and codomain handles at that head, and the substitution call that produced the output. `derive_application` proves that this evidence derives the returned typing judgment in any relation with the declarative Pi-elimination rule. The repository's Lean core expresses the same rule as `HasType.app` in [Dependent.lean](../dependent/Dependent.lean).

## Premises of the proof

The arena associates stable meanings and node contents with valid handles. Context, signature and level scope remain fixed across these child operations. Successful inference and checking in the child dispatcher establish their typing judgments, including when the dispatcher uses its inference cache. Successful weak-head normalization preserves meaning modulo definitional equality. Successful substitution implements capture-avoiding substitution at the top binder. These semantic operations are abstract in the Verus program.

The ordinary branch calls the kernel's internal comparison operation. This path separately checks the domain's sort. It relies on the internal comparison at that universe to justify transport from the inferred argument type to the domain. The proof assumes such transport after a successful comparison at these exact inputs. The public conversion entry checks both operands before entering comparison, so its entry theorem alone cannot discharge this internal obligation.

This establishes partial correctness on the two application continuations. The remaining scheduler and child frames, cache reuse, the semantic correctness of the comparison algorithm and the full term representation remain separate obligations. Neither termination nor completeness follows from this proof.

## Concrete certificate proofs

The concrete certificate checker also derives the result of a closed application whose callee directly names an ordinary bodyless function declaration. This covers arbitrary nonempty signatures of such functions with literal domains and literal or variable codomains. The callee takes no universe arguments and must have zero universe parameters. The argument and requested type are literals. For a declaration `f : Π (A : Type₁), A`, passing `Type₀` returns the argument handle `Type₀`, while passing `Strict₀` returns `Strict₀`. Acceptance requires the caller's grants to contain the ordinal of that particular declaration.

For this fragment, the receiver checks declaration formation in order, infers the argument, compares it with the declared domain and substitutes into the callee's own codomain. The proof follows the generation-checked free-variable bound from decoding through sharing and allocation. This rules out treating the bound variable as closed when substituting.

The receiver also handles applications of a lambda with a literal annotation, a literal or variable body, a literal argument and a literal requested result. This includes closed certificates with an empty signature and no grants. For example, `(λ x : Two, x)(zero)` has type `Two`. If the annotation is `Type₁` and the argument is `Type₀`, the identity lambda returns a term of type `Type₁`.

The checker verifies the annotation is a type, binds it while inferring the body, restores the outer bindings, and inserts a Pi node with the inferred body type as its codomain. The same inference cache survives these operations. The application opens that returned Pi and checks its argument and result through the existing continuations. The proof at the request entry is `verify_lambda_request`. A nested lambda or a compound domain, body type or argument lies outside this proof.

## Direct lambda checking and nested substitution

The concrete receiver also checks a lambda directly against a requested Pi with literal domain and codomain. It verifies that the Pi forms a type before checking the lambda's annotation. A different annotation must itself type-check, and the annotation comparison must succeed before the body can use the new binding. The body may be a literal or a variable. `verify_direct_lambda` relates the result to the independent caller's requested type. [Direct checking](../ground/direct_check.rs.in)

The same receiver now reads the full physical caller key. On a successful call, `read_function_request` returns the decoded judgment and derives the checking rule for a direct lambda, an applied literal lambda or an application of a named ordinary assumption, within the shapes above. The last case also identifies the specific granted ordinal. The observer also gives the formation rule when the submitted term is a recognized Pi or Sigma. Its caller supplies bytes and grants. The receipt supplies the witness, and the parser supplies the requested type. [Receiver theorem](../ground/physical_functions.rs.in)

For nested codomains, the concrete substitution proof covers any finite represented body and replacement. The compiled receiver checks type abstraction and repeated application at depths 1, 2, 6 and 17. It also checks open variables and open function types against two distinct caller-supplied type parameters. End-to-end derivability of those nested receipts still requires the typing and conversion proofs for intermediate open function types. [Substitution proof](../remapping/README.md) · [Compiled client](../../receiver/examples/nested_lambdas.rs)

## Running the checks

Run `python -B soundness/application/check.py` with the pinned Omega checkout and Verus installation. Set `VERUS` to the pinned executable when it is outside the usual local cache. The runner requires all 14 isolated changes to the source arms to fail verification, runs the two targeted kernel tests through `mbx`, then runs the argument-dependent Rust client against the public kernel API.
