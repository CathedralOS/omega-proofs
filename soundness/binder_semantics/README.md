# Conversion under dependent binders

A dependent function type (Pi) and a dependent pair type (Sigma) both allow the second type to mention the first value. Lean proves that comparing two domains in the outer context and comparing the two codomains under the **left** domain preserves the type's inhabitants. The proof covers every finite mixture of Pi and Sigma, with arbitrary nesting in either child.

[BinderSemantics.lean](BinderSemantics.lean) indexes types, contexts and de Bruijn variables by binder depth. A valid environment supplies a value of the declared type for each binder. A function inhabits Pi when it returns a value of the correct dependent codomain for every valid argument. A pair inhabits Sigma when its first component belongs to the domain and its second belongs to the codomain at that first component. The model takes the function predicate, partial application and pair constructor as parameters.

| Lean theorem | Claim |
| --- | --- |
| `extend_eq` | Equal domains admit the same extended environments, including the same value for the newly bound variable. |
| `nested_sound` | Every derivation built from sound leaves and the two binder rules preserves membership, in both directions, at every valid assignment. |
| `nested_spaces` | For any such pair of child derivations, the mathematical dependent function spaces are equal Lean types and the mathematical dependent pair spaces are equal Lean types. Codomain equality is required only at arguments that satisfy the left domain. |
| `check_derives`, `derives_check`, `check_sound` | The recursive Boolean comparator accepts exactly the binder derivations over its leaf checker. Each acceptance preserves membership if every accepted leaf comparison preserves membership in its supplied context. |

The example model has numbers, pairs, the identity function, and constant functions. One verified family of singleton types is equal to zero precisely under the illustrated zero-domain restriction, and fails the same conversion under an unrestricted binder. In a second example, a Sigma containing a Pi refers back to the outer value across the inner binder. Lean checks that a particular constant function belongs to the family and that the identity function fails on an argument different from the outer value.

## Run

From the repository root with the version in `lean-toolchain`:

```text
python -B soundness/binder_semantics/check.py --lean /path/to/lean
```

The runner requires all 16 exact axiom reports and a proof error at the named witness in each of five mutants. The mutants enter the right domain for the codomain comparison, skip the domain, skip the codomain, accept a Pi against a Sigma, and capture an outer variable under the inner binder. The default output directory is `.out/binder-semantics/`.

## Scope

`LeafSound` is an explicit premise for primitive comparisons. The concrete example discharges it for every atom in its own language. The general binder proof covers any such leaf relation, including incomplete checkers. `nested_spaces` uses Lean's `propext` and `Quot.sound` through function extensionality. The other reported results use `propext`. The source introduces no axioms.

The recursive Lean comparator specifies the binder fragment. Applying its result to a Rust execution requires a representation of the actual terms and contexts, successful child conversion with the same meaning, and a proof that the continuation enforces the two premises. Other conversion paths, including reduction and proof irrelevance, require separate soundness arguments. The result makes no termination or completeness claim for Omega's full checker.
