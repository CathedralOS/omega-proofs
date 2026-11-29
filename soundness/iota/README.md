# Computing an inductive recursor on a constructor

When Omega folds over a constructor, the kernel must use that constructor's branch, pass its fields in declaration order and make each recursive call on the right child. For a mutually defined family the child can belong to a different member. For an indexed family the result type can depend on the particular child value as well as its index.

## What is proved

| Part of the check | Machine-checked result |
| --- | --- |
| Register the declarations | After checking the family and parsing its constructors, a successful registration publishes the constructor ordinals, field counts, ordered recursive-field data and each recursor's target and arity. The type comparison requires the generated canonical syntax. [Registration and assumptions](../iota_registration/) |
| Find the constructor | Weak-head reduction recognizes the correct family and exact number of fields. It reuses a partially applied recursor only when the application chain starts at the current recursor. [Dispatch proof](../iota_dispatch/) |
| Compute the branch | Verus checks the selected branch, each family-specific cached prefix, the ordering of ordinary fields and recursive results, and the parameters and earlier fields used to instantiate each recursive call. [Rust projection](check.py) · [Loop invariants](Assembly.rs.in) |
| Construct one recursive call | Lean derives the exact term from a successful construction, including successful universe substitutions, child indices, argument order and lambda domains. Substituting below binders preserves typing in the covered dependent-function fragment. [Individual hypothesis proof](../iota_hypothesis/) |
| Interpret the result | Lean's independent indexed tree recursor computes at the exact constructed tree. The source-derived branch assembly implements that equation when its selected method and constructed child terms have their required interpretations. The proof derives the recursive results in order from successful execution. [Eliminator](Eliminator.lean) · [Composition and hypotheses](Assembly.lean.in) |
| Locate bound variables in the generated recursor type | For every representable telescope segment, each of the 13 variable expressions in `build_recursor_type` selects its intended binder and ordinal, even when surrounding groups are empty. [Source extraction](binders.py) · [Binder lookup proofs](Binders.lean.in) |

For the natural-number family, Lean checks an instance where the result type itself varies with the input. On every input `n` the staged evaluator returns `Fin.last n : Fin (n+1)`, the largest of the first `n+1` naturals. Its zero and successor steps call the source-derived branch assembly. Induction supplies the recursive child's value. The successor method must use the result for its own predecessor. Returning a smaller value in the correct type invalidates the theorem. [Natural-number instance](NatRec.lean)

## What the proof assumes

The [branch typing proof](../iota_formation/) derives the types of the generated branch and the reduced term from judgments about the corresponding fields, motives and applied functions. Its compiled example distinguishes two well-formed types naming different recursive children at the same index. The abstract eliminator theorem below still has separate semantic interpretation premises.

The Verus projection operates on a well-formed block with representable declaration numbers, counts, shifts and slices. It interprets arena handles through contracts for insertion and application. The single-field constructor interprets shift, universe instantiation and substitution through its operation interface. The projections and their correspondence to the pinned source are reviewed parts of the trust boundary. The runner checks source hashes and the expected Lean axiom reports, including `propext` and, where used, `Quot.sound`. [Arena representation](../arena_tree/) · [Shifts](../term_shift/) · [Telescope substitution](../telescope/)

The general typed theorem assumes that the parsed fields describe the mathematical constructor, its selected branch has the declared type after application to the ordinary fields, and each constructed recursive call denotes the eliminator on that child. Registration checks the recursor type against Omega's generator. Proving that the generator gives all those judgments for every admitted block requires more than identifying its variable references. General conversion, head normalization and preservation of the authored source theorem also remain open. [Kernel goal](../README.md)

## Reproduce

Run `python -B verify_soundness.py` with the repository's pinned Lean, Verus and Omega toolchains. For focused checks, first run `python -B -m soundness.iota_hypothesis.check` and then `python -B -m soundness.iota.check`. Use `--lean` and `--verus` to select the executables and `--hypothesis` to locate the compiled single-field proof when using a custom output directory. The runner saves the generated source, positive decisions and the failures expected from changing the implementation in memory. End-to-end tests submit encoded certificates to the public receiver. [Compiled cases](../iota_cases/)
