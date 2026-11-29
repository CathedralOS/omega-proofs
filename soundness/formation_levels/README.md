# Universe levels of sorts, Pi and Sigma

Omega folds successors and maxima of literal universe levels when it forms types. Lean proves that these folds give the same value as the corresponding unfolded universe expression under every natural-number assignment to the parameters. It also checks that both expressions compare equal in the existing Lean model of universe normalization. [Formation proofs](FormationLevels.lean.in) · [Universe denotation and normalization](../levels/UniverseLevels.lean)

A literal successor fails exactly at `u32::MAX` on representable inputs. The bound applies to the payload of each literal and parameter. A symbolic expression whose value exceeds that bound can still be constructed. Both successful operations preserve parameter scope and representability. [Checked boundary and scope](FormationLevels.lean.in)

The sort of a sort is relevant. Pi takes its kind from the codomain. Sigma is strict exactly when both operands are strict. For Pi and for the sort of a sort, the proof constructs the existing dependent calculus judgment at the unfolded universe and proves that its level agrees with the compiler’s chosen level. The calculus has no Sigma constructor, so its result here covers the returned kind and universe. A checked operand sort, scope validation, level cloning, and insertion into a live arena are supplied by the surrounding checker. [Typing judgment](../dependent/Dependent.lean) · [Leaf implementation proof](../typing)

The runner reads the two source blobs at the pinned Omega revision and validates the operations used by both typing call sites. Its extraction translates the `u32::checked_add` bound, unsigned maximum, enum matching and allocation of finite level nodes into Lean. These operation translations and the representation of live Rust values are trusted. The Lean proofs quantify over every finite level in that representation. The normalization comparison theorem uses the existing Lean model. The separate Rust normalization proof states its own offset bounds. [Source extractor](check.py) · [Rust normalization verification](../levels/README.md)

Run this from the repository root after building `Dependent.olean` in the substitution output directory.

```sh
python -B -m soundness.formation_levels.check --lean /path/to/lean --compiler .omega --substitution .out/term-substitution
```

The runner checks thirteen exact theorem and axiom reports, then modifies source operands and operations in memory. Changing the successor increment, omitting a symbolic successor, folding with minimum, duplicating the left maximum operand, forgetting the domain level, or altering any of the three sort-kind rules breaks the corresponding theorem. Generated sources and diagnostics are retained under `.out/formation-levels`.
