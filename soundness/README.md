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
| Head reduction | A source reader translates all eight arms of the pinned Rust frame/constructor match into Lean. Lean proves agreement with the independent rule table for every represented frame, head and assignment of handles. Changing Rust's Boolean-one arm to return the zero branch breaks the correspondence theorem. [Rules](reduction/Rules.lean) · [Source reader](reduction/check.py) | This covers selection and operand order inside the match. The pending frame stack, arena operations, fuel accounting, definition unfolding and native recursor implementation still need refinement proofs. |
| Beta reduction | Lean proves type preservation for simply typed functions over `Two`, including open terms under any number of binders. It proves the depth-based substitution model agrees with capture-avoiding substitution. The compiled Rust certificate checker accepts the free-variable result and rejects the same certificate with a captured variable of the same type. [Preservation proof](reduction/Beta.lean) · [Kernel control](../receiver/examples/beta_capture.rs) | Connect the arena-based Rust traversal, caching and bounded indices to the substitution model, and extend preservation to dependent types. |
| Universe-level equality | The Lean work-stack model terminates. Successful equality preserves the numerical meaning for every assignment of universe parameters. The public Rust API is also checked on a fixed collection of expressions. [Proof, comparison and scope](levels/README.md) | Establish refinement of Rust storage, arithmetic and the remaining universe judgments. |
| Receiver authorization | The model proves that acceptance enforces the supplied expected key and grants. Its derivability theorem explicitly assumes a sound kernel judgment and a correct dependency closure. The production single and batch APIs are exercised with independent expected judgments. [Proof, receiver paths and controls](admission/README.md) | Prove the key encoders, closure, single and batch implementations meet those premises. Structural artifact loading and source checking are distinct entry points. |

The source reader is trusted for its small Rust pattern and expression
translation. Its input comes from the clean compiler checkout selected by
`omega-revision`. The argument uses Lean's kernel and the logical
dependencies printed per theorem. Differential checks exercise compiled Rust
and its toolchain on the recorded inputs.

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
   the checked judgment. An audit of the unused generic declaration path is
   one instance of that source obligation.

Run `python -B verify_soundness.py` from the proof repository with the same
Lean and mbx setup as the theorem ports. It records pins, generated Lean,
axiom reports, Rust decisions and the deliberate failure in a new directory
under `.out/`. The full kernel and source-compiler guarantees remain open.
