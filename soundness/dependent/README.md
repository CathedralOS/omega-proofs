# Dependent substitution and beta preservation

Lean proves that substituting a well-typed environment into a dependent term preserves its type, with the same substitution applied to that type. Consequently, applying a typed lambda to an argument and contracting its beta redex both give a term of the instantiated codomain. This is an independent calculus for Omega's Pi fragment. [Lean development](Dependent.lean)

For example, consider `(λ X : Type₁. λ x : X. x) Type₀`. Under the type binder its codomain is `Π x : X. X`; after application it is `Π x : Type₀. Type₀`. The proof checks both the application and its reduct, `λ x : Type₀. x`, at that type. A separate theorem shows that passing `Strict₀` in place of `Type₀` gives a syntactically different instantiated codomain.

**Rules and premises**

- `Tm n` has exactly `n` term variables available, represented by `Fin n`. A context extension stores a type in the preceding context. Only a Pi's codomain and a lambda's body enter the extended scope. `WellFormed` requires each stored binding type to have a universe.
- Universe levels have constants, scoped parameters, successors and maxima. Either sort at level `i` has type `Type(next i)`. If the domain has a sort at `i` and the codomain has a sort at `j` in the extended context, their Pi has the codomain's sort kind at `max(i,j)`. These are mathematical levels with syntactic equality.
- Lambda typing requires a formed domain, a formed codomain in the extended context and a body of that codomain. Application requires the argument at the function's domain. Its result type is the codomain with that argument substituted.
- The modeled conversion rules change a type annotation in either direction between `(λ x : A. B) a` and `B[a]`. Both require `A` at a universe, `B` at a universe under its binder and `a : A`. Other constructors use syntactic type equality. The proof does not appeal to an untyped conversion oracle.

The substitution proof proceeds by induction on typing, including both conversion rules. It first proves variable renaming, lifting of a typed substitution beneath a binder, and composition of simultaneous substitutions. In the application case, substitution must commute with instantiating the codomain. In the lambda case, existing substitution images must be weakened to prevent capture.

Run from the repository root with its pinned Lean.

```sh
python -B -m soundness.dependent.check --lean /path/to/lean
```

Lean reports `propext` and `Quot.sound` for renaming, simultaneous substitution, beta preservation and the typed example. The codomain dependence witness uses `propext`. The two negative controls capture free variables beneath a binder or assign the reduct a different codomain. The runner saves the elaborator reports under `.out/dependent/`.

This theorem covers typed beta at the application root with explicit formation premises. Full kernel conversion, including eta and strict proof irrelevance, preservation under arbitrary reduction contexts, and a refinement proof for production Pi/lambda/application inference remain open. The formation rules follow Omega's [kernel correspondence table](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/wiki/spec/proofs/kernel_metatheory.md#L583-L593).
