# Registering reduction rules for a checked mutual block

Before publishing any constructor or recursor metadata, Omega checks **every supplied recursor** against the type it builds for that particular mutual member. The Verus proof covers this validation pass and the two loops that register the metadata later consumed by iota reduction. It also shows what the diagnostic names when a recursor is rejected. [Source projection](check.py) [Verus postconditions](Registration.rs.in)

Let `b` be the base declaration ordinal, `M` the number of mutually defined families, and `K` the total number of constructors across the block. Family `m` occupies `b + m`. The checked registration has the following layout.

| Registered declaration | Ordinal | Data available to reduction |
| --- | --- | --- |
| Constructor `c` | `b + M + c` | Its global owning family equals the declaration's own `inductive` field. Its minor ordinal is `c`, even when several families have constructors. It records the block's parameter count and this constructor's field count. |
| Recursor for member `m` | `b + M + K + m` | Its family is `b + m`. It records the block base, mutual count, family universe arity, parameter count, **this member's** index count and the global minor count `K`. Every recursor reads the same immutable ordered rules. |

Rule `c` contains exactly the checked recursive-field list of constructor `c`. Equality covers each field ordinal, target mutual ordinal, ordered argument binder domains and index arguments. The declaration sequence grows in constructor-then-recursor order and consumes `2*M + K` declarations from the original block. The lookup theorem preserves every map entry outside its own inserted ordinal range. The proof permits an empty constructor list.

The recursor declaration must have the right owner, no body and universe arity one greater than the families' arity. Its supplied type must be **structurally equal** to the result of `build_recursor_type` for the exact base, member, level arity, common parameter telescope, every index telescope and all parsed constructors. A rejection at this phase occurs at the first failed recursor's absolute ordinal. The two metadata maps and declaration prefix as they stood **after the families were appended** are unchanged. The outer public checker propagates the error. [Pinned validation and registration](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/inductive.rs) [Signature storage](https://github.com/CathedralOS/Omega/blob/67cc23a6d86eb0a2c88f6bdc08e139ab9367dddd/source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/signature.rs)

## Formation and representation premises

The public signature checker enters at the first family in a block. The proof takes the parsed family indices, common parameters, typed constructor fields, output indices, and recursive-field records from the preceding formation pass. It separately checks the source’s constructor-header computation against the owning family and ordinal, and audits the handoff of this owner and the recorded field lists into `ParsedConstructor`. Earlier checks carry the meanings of the parameter and index telescopes, constructor return heads, field sorts and recognized strictly positive occurrences. The proof establishes exact transfer of those inputs. The semantic correctness of the entire generated recursor type and metatheoretic positivity remain separate obligations. [Field-formation proof](../inductive/README.md)

The extraction uses the pinned validation and publication expressions, lowering Rust iterators to indexed loops. It represents private copy-on-write signature storage by the owned vectors and hash maps after `Rc::make_mut`. It uses Verus's standard-library contracts for `HashMap::insert` and `Rc` cloning. Sharing a parsed recursive-field list models the ownership move into a rule; the lookup postcondition compares every field in the ordered list. The type builder and structural-equality routine have explicit result contracts. Integers must represent the block interval in both `usize` and `u32`, and the family universe arity must admit a successor. The theorem covers successful, representable blocks and the recursor errors described above.

## Reproduction

Run `python -B -m soundness.iota_registration.check --verus <path-to-verus> --out .out/iota-registration` from the proof repository root. The integration entry is `soundness.iota_registration.check.check(verus, compiler, out)`. The runner verifies the full projection, requires each changed source expression to fail a proof, and uses `mbx` to lint and run a compiled check of the pinned public signature API.

The compiled fixture has a nonzero base and two members with different index counts. The checker accepts the canonical block. It rejects a body, wrong arity or wrong owner with `InvalidInductiveDeclaration`. Supplying the other member's type or a beta expansion that the public conversion API independently accepts produces `InvalidRecursorType`. With two faulty recursors it identifies the first one. [Compiled fixture](Probe.rs)
