# Dependent Pi and Sigma formation

The Rust proof checks what the kernel returns after inferring a dependent function type (Pi) or dependent pair type (Sigma). It follows the two inference frames from the original declaration of the domain and codomain to the returned sort handle.

The first frame asks for the domain's type under the caller's existing bindings. The kernel normalizes that inferred type and requires a sort. It then appends the original domain to the bindings and asks for the codomain's type. The second frame normalizes the codomain's inferred type in that extended context, requires a sort, and restores the caller's bindings. The proof also checks that the caller's pending frames, signature, and universe-parameter count survive every successful return.

The returned level denotes the maximum of the two input levels for **every** assignment of natural numbers to universe parameters. The proof runs the shipped maximum operation and level-cloning traversal against their Verus contracts in the same generated module. Pi inherits the strictness of its codomain. Sigma is strict precisely when both domain and codomain are strict.

## Scope

The runner reads the pinned Rust implementations of `judgments::drive`, `inferred_sort`, the two formation frames, and the level operations. It specializes the scheduling loop to one Pi or Sigma and two successful child returns. The extracted dispatch arms push and pop their actual frame values. The two sort witnesses recorded in the returned projection are ghost values in Verus.

Child inference supplies a typed result for the scheduled term under the current signature, universe arity, and ordered bindings. It must restore its caller's stacks on success. This contract includes cache hits and any child judgments that use conversion. The proof assumes that successful weak-head normalization returns a convertible type under the same signature, and that live arena handles retain their represented terms across insertions. It proves that both child judgments actually reach sorts under those contracts. Soundness of the entire inference and conversion driver, cache correctness, and the relationship between the abstract typing judgment and the full type theory remain separate obligations.

## Run

```text
python -B -m soundness.formation_rust.check --verus PATH_TO_PINNED_VERUS
```

The importable entry is `check(verus, compiler, out)`. The output directory contains the generated Rust and each Verus decision. Eleven mutations test dispatch, child subjects and contexts, caller binding restoration, which type gets normalized, both strictness rules, either ignored input level, and closed maximum arithmetic.

The concrete receiver also proves formation for an arbitrary literal domain and a codomain that is either a literal or a de Bruijn variable. For example, in `Π A : Strict 3. A`, lookup returns the actual stored binder, and the independent rule requires the result `Strict 4`. For the corresponding `Σ`, it requires `Type 4`. The receiver verifies both child inferences in its mutable arena, enters and restores the binding, and compares the resulting sort with the independently supplied goal. It uses the actual formation continuations, the outer check loop, a shared inference cache, and the sort comparison. An index beyond this binder cannot supply a successful child inference. [Source projection](../ground/products.py) · [Receiver theorem](../ground/product_rules.rs.in) · [Compiled controls](../../receiver/examples/product_formation.rs)

The ground driver runner checks this theorem for all represented literal levels and atom goals under an empty local context. Nested products, applications in either child, symbolic levels and nonliteral annotations remain outside this receiver specialization. The general receiver's wire and signature obligations still apply.
