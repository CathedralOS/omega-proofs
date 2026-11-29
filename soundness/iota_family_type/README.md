# Family motives and the recursor result

For any valid target in a mutual inductive block, Lean proves that the generated recursor type denotes a well-formed dependent function type. The proof derives the types of every application in each family motive and in the final result. It assumes the given family declarations, parameter and index domains, and the separately constructed constructor method domains are well formed. The methods are often called the recursor’s minors.

In the motive for family `m`, the family constant at `base + m` receives the identity list of universe parameters, then all shared term parameters, then this family’s indices. A value of the resulting family supplies the last input to the motive. Its output lies in the fresh elimination universe at `level_arity`. In the final telescope the proof retrieves the *typed* motive from its actual binder, applies it to each target index, and finally applies it to a value of the instantiated target family. The indices may depend on their predecessors and on the actual shared parameters. Other motives may have different index types and counts.

## Checked statements

- `motive_syntax`, `result_syntax`, and `outer_syntax` establish exact expression equality. The projection translates the production assignments, term constructors, argument fields, loop operands and direction into expression folds. It checks the universe enumeration, source widths, family enumeration, target selection and minor order at extraction time.
- `motive_meaning` and `target_meaning` give the full denotation of each telescope. `telescope_apply` specializes a dependent function one argument at a time using membership in the current domain. `applied_family` derives membership in the declared family universe after both argument spines.
- `rows_formed` derives formation of every mutual motive from the corresponding family declaration and index domains. `generated_formation` forms the full expression under the actual order of parameters, motives, methods, indices and the major argument. The target is identified by splitting the family array at its valid ordinal. `split_member` retrieves its value and membership from the actual motive telescope, including the precise preceding environment.

## Hypotheses and source correspondence

The explicit Tarski-style model supplies codes for types, membership of values in a code, universes indexed by the level-parameter position, and the ordinary formation and application laws for dependent functions. It interprets a bound variable by lookup from the right and a shift as insertion of an environment segment at the stated cutoff. The named declarations must have their dependent parameter/index telescope types at the identity universe arguments. The theorem quantifies over models satisfying these laws. It concludes code formation. A particular returned sort level for the entire recursor, Rust type inference, construction of a model of the whole kernel, and arena allocation correctness remain separate obligations.

The runner requires the reviewed working blob and compiler revision in `omega-revision`. It projects the selected parts of `mathematical/inductive.rs::build_recursor_type`; it uses natural sizes under the hypothesis that every Rust size, cast, sum and difference at these sites is representable and each subtraction has its intended nonnegative result. The enumerated inputs must be well-formed parsed family and constructor arrays. `E.shift` records the exact operation, and its interpretation assumes capture-avoiding weakening. The constructor method builder supplies one well-formed domain in constructor order under the actual parameter and motive context.

## Grants when reduction calls another family

A mutual recursor can call a sibling whose declaration never appeared in the submitted term. Lean proves that each generated recursor type in the block mentions the same set of declaration ordinals. The part of its return type specific to the chosen family mentions exactly what its motive already mentions. Every sibling includes that motive, every other family's motive, the same parameters and the same constructor methods. The proof allows arbitrary globals inside index types and method domains. A second theorem evaluates the expressions as finite trees and proves that shifting variables under binders preserves all global references. [Generated types and grant theorem](Grants.lean) · [Finite-tree interpretation](../iota_formation/GrantTrees.lean)

For a finite declaration graph, the grant theorem permits arbitrarily many implicit sibling calls interleaved with ordinary edges through declaration types and bodies. Any ordinary opaque declaration reached this way was already covered by the grants for the original roots. It assumes each included block fits its declaration table and its recursor rows are bodyless, native, and have the structurally checked types. The source adapter checks how Rust selects each generated type, admits the supplied row, and computes the sibling ordinal. The physical member guard proves that the supplied type unfolds to the canonical builder’s returned tree. Identifying that builder output with the Lean tree and validating the registered reduction metadata remain separate proof obligations. [Source bindings and controls](grants.py) · [Physical member guard](../structural/recursor_guard.rs.in)

The Rust example gives only the second family an index. Its index type unfolds to opaque declaration 0. The example checks the closure starting from each recursor alone, runs both through the public receiver with the required grant, and checks rejection with no grant or an unrelated grant. Reducing the second family's method forces a call into the first family. [Public receiver example](../../receiver/examples/mutual_recursor_grants.rs)

## Run

```text
python -B -m soundness.iota_family_type.check --lean PATH_TO_PINNED_LEAN
```

The integrated API is `check(lean, compiler, out)`. It writes the generated module `Family.lean`, its importable `Family.olean`, and the axiom log to the output directory. Eleven single-source mutations must fail their designated exact-expression theorem. They change identity levels, the elimination universe, either family constant, the index cutoff, the major application direction, the selected motive, a result index, the major variable, or the order of index or method binders.
