# Kernel soundness

The target is a theorem about every successful check by the shipped Omega
implementation. The caller supplies a judgment and the assumptions it permits.
If the receiver accepts a certificate, its proof must derive that judgment
from those assumptions in Omega's declarative calculus. A budgeted checker
can refuse a valid proof while satisfying this implication.

The raw kernel checks the expected type carried by the certificate. The
receiver adds the caller's independent expectation and grant policy. The
compiler has a separate obligation to preserve the source theorem's meaning
and obtain the required verdict before it reports a proof. [Omega's judgments and trust boundary](https://github.com/CathedralOS/Omega/blob/a23d6d7c3f2836c6f2beeebee2587edc5ccfa291/wiki/spec/proofs/kernel_metatheory.md)

## What the checks establish

| Component | Evidence | Remaining implication |
| --- | --- | --- |
| Batch certificates | Verus checks that every successful batch checks the term and expected type at the same input ordinal under its own ordered bindings and universe arity. A cached signature must match the entire declaration sequence. Eight broken versions fail verification. [Batch proof](batch/README.md) | Relocation during import, signature formation, sort and type checking, and the translation of the Rust loops remain explicit assumptions. |
| Leaf typing and variable lookup | The leaf rules cover variables, universe sorts, the Boolean type and its inhabitants, the empty type, declared constants and rejection of the dummy term. The lookup proof identifies the exact binder and shift distance, including refusal at the integer limit. [Leaf rules](typing/README.md) · [Lookup and overflow fix](context/README.md) | The returned type is characterized relative to live arena entries, insertion, variable shifting and universe substitution throughout a term. Dependent constructors and conversion require further proofs. |
| Declaration order | Verus proves that successful signature formation checks each ordinary declaration and its optional body against the preceding declarations, and passes consecutive blocks to native inductive formation. The resulting signature has exactly the input declarations in order. [Formation proof](signature/README.md) | The proof assumes correct sort, type and native block checking and a faithful representation of the signature. |
| Cloning and substituting universe levels | The production worklist preserves the structure of every finite level on cloning and substitutes the requested arguments on instantiation. It reports the first missing argument in traversal order. The proof also replaces the assumed clone operation in leaf typing. [Substitution proof](level_substitution/README.md) | The generic callback must have stable behavior. Substitution throughout an arena of terms remains separate. |
| Single-certificate acceptance | Verus checks the production entry point's sequencing. Every locally declared type is checked against exactly its preceding bindings, then the certificate's term is checked against its expected type in that completed context. Removing a formation check or passing the term as its own expected type breaks the proof. [Source extraction](certificate/check.py) · [Primitive contracts](certificate/entry.rs.in) | This is conditional on syntax sharing preserving meaning, signature checking establishing validity, and successful primitive sort and type checks yielding declarative derivations. The arena and context representation also need refinement. |
| Head reduction | A source reader translates all eight arms of the pinned Rust frame/constructor match into Lean. Lean proves agreement with the independent rule table for every represented frame, head and assignment of handles. Changing Rust's Boolean-one arm to return the zero branch breaks the correspondence theorem. [Rules](reduction/Rules.lean) · [Source reader](reduction/check.py) | This covers selection and operand order inside the match. The pending frame stack, arena operations, fuel accounting, definition unfolding and native recursor implementation still need refinement proofs. |
| Head operand selection | Verus checks the extracted Rust `weak_head_focus` body. For each eliminator it selects the operand prescribed by the independent rules and the matching slot in the production term layout. Changing the identity eliminator's slot breaks the proof. [Extraction](reduction/check_focus.py) · [Contracts](reduction/focus.rs.in) | Handles are abstract values represented by integers. This result covers field selection before the normalizer reads or replaces an arena node. |
| Rebuilding a term | For all 18 compound constructors, Verus checks the macro-expanded Rust rebuild method. Given the required number of replacements, every child occupies its designated slot and the constructor stays the same. Swapping the two children of a pair breaks verification. [Extraction](reduction/check_rebuild.py) · [Slot contract](reduction/rebuild.rs.in) | The caller must supply children of the correct arity and meaning. Leaf cloning and allocating the result in the arena are separate operations. |
| Beta reduction | Lean proves type preservation for simply typed functions over `Two`, including open terms under any number of binders. It proves the depth-based substitution model agrees with capture-avoiding substitution. The compiled Rust certificate checker accepts the free-variable result and rejects the same certificate with a captured variable of the same type. [Preservation proof](reduction/Beta.lean) · [Kernel control](../receiver/examples/beta_capture.rs) | Connect the arena-based Rust traversal, caching and bounded indices to the substitution model, and extend preservation to dependent types. |
| Binder scope | For every finite binding tree, Lean proves that a recorded bound permits skipping a subtree only when remapping it would leave it unchanged. This includes the running maximum used to accumulate the bound. The Rust check exercises shifting, substitution and free-variable detection at every field of the 18 compound term constructors. [Scope proof](binders/Scope.lean) · [Rust check](../receiver/examples/binder_fields.rs) | Connect abstract tree edges and a recorded summary to the live arena, its generations, rebuilds and import. |
| Universe parameter scope | Verus verifies the entire pinned Rust `check_level` loop with ghost invariants. For every finite level expression and every `u32` arity it terminates and succeeds exactly when every parameter index is below that arity. Separate mutations at the boundary and in the work stack fail verification. [Extracted loop and controls](binders/check_level.py) · [Independent predicate and contracts](binders/level_scope.rs.in) | This uses Verus's specifications for Rust references, `Box` and `Vec`. Binding a level parameter to a value and checking a complete universe instance remain separate obligations. |
| Universe-level equality | Lean proves the normalizer's mathematical model sound. Verus proves that a true result from Rust's `levels_equal` implies equal denotations for every parameter assignment, including the normalizer, derived equality, and the standard-library map comparison. The public Rust API is also compared with Lean on 7,921 inputs. [Proof and reproduction](levels/README.md) | The Rust proof assumes two map-operation contracts and that each input's all-zero valuation fits in `u64`. Showing that admitted inputs establish this bound and proving the remaining universe judgments are open. |
| Universe ordering | Lean proves the ordering rule for every assignment of universe parameters. Verus checks the Rust comparison used for inductive field universes, including matching offsets by parameter. [Proof and assumptions](levels/README.md#universe-ordering) | The Rust normalizer's input bound and two map contracts also apply here. The order proof assumes the standard value iterator returns the greatest offset or zero for an empty map. |
| Assumption dependencies | Lean proves that the graph traversal finds exactly the reachable opaque assumptions. Verus checks the representation of every term and declaration kind and the worklist transitions of a completed traversal. The compiled Rust traversal agrees with Lean on 1,024 combinations of signatures and roots. [Closure proof and boundary](closure/README.md) | Relating the Rust collections and their loop execution to the verified transitions assumes valid handles and formed signatures. Termination of the compiled traversal remains open. |
| Structural equality | For live terms in a finite acyclic arena model, Verus proves that the kernel's structural comparison terminates and returns true exactly when the two unfolded, ordered trees agree. It checks the handling of shared nodes, child order and constant payloads. [Proof and implementation boundary](structural/README.md) | This requires faithful live handles, payload equality, the representation of child edges and the translation of the paired worklist. Structural comparison is one part of typed conversion. |
| Receiver authorization | Verus checks that the production single-proof receiver compares the caller's complete key and source identity, requires a closed judgment, calls the kernel and checks every dependency grant. The Lean model explains when acceptance implies derivability. The single and module APIs are exercised with independent expected judgments. [Production receiver](receiver/README.md) · [Policy model and module controls](admission/README.md) | The decoder, encoder, kernel judgment and closure have explicit contracts. Semantic identity additionally requires the key to distinguish different statements. The full module receiver still needs an implementation proof. |

The source reader is trusted for its small Rust pattern and expression
translation. Its input comes from the clean compiler checkout selected by
`omega-revision`. The argument uses Lean's kernel and the logical
dependencies printed per theorem. The Rust proofs use the pinned Verus
verifier, its library specifications and SMT solver. They apply to the
extracted code under the listed preconditions. Differential checks exercise
compiled Rust and its toolchain on the recorded inputs.

## What remains for the full theorem

1. Define the full independent typing and conversion judgments, including the
   level discipline, strict propositions, identity elimination and the selected
   native inductive profile. Record any metatheory assumptions explicitly.
2. Establish that each successful Rust inference, conversion and signature
   check produces a derivation. Include the substitutions, caches, inductive
   block checks, recursive eliminators and arena representation they rely on.
3. Compose those results for single and batch certificates. Account for context
   formation, import, signature reuse and the transitive dependencies of both
   the proof and its expected type.
4. Connect the caller's independently authorized statement and grants to that
   derivation along every API that claims theorem verification. Separately
   trace each compiler proof-success path from its authored declaration to
   the checked judgment. The compiler now checks the generic list double-reversal
   proof with its element type left arbitrary. [Source proof and controls](../proofs/List.reverse_reverse/)

Run `python -B verify_soundness.py` from the proof repository with the same
Lean and mbx setup as the theorem ports, and the pinned Verus executable
on PATH or specified by `VERUS`. The equality proof also reads the pinned
Rust 1.100.0 `rust-src` component. The [universe checks](levels/README.md)
give its version and scope. The runner records pins, generated Lean,
axiom reports, Rust decisions and the deliberate failure in a new directory
under `.out/`. The full kernel and source-compiler guarantees remain open.
