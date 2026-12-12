# Ordinary Rust native input admission

A source build used to skip the saved program policy check, and components
can be compiled separately. A report on the root could therefore miss a
dependency. The Rust driver now screens the immutable Psi input for both
source and saved products before native lowering. This includes shared
test cohorts. Each newly emitted component gets its own scan before
lowering. Reuse still depends on the component cache's identity checks.

The [ordinary projection](PSISYNC-V6.1.md) visits the whole module,
including dormant bodies and global obligations. When a cohort or export
has no default entry, the driver uses a member of the execution scope for
the module membership check. The scan never prunes by reachability.
The existing driver remains responsible for entry selection and identity.

| Input row | Result |
| --- | --- |
| Ordinary computation | Passes this check |
| Typed may-block declaration | Passes, subject to checking the actual calls |
| Boundary call or process exit | Still requires provider and authority checks |
| Any other nonzero tag | Refused, even when the same tag also identifies a declaration or a call |

This rejects actual suspension, callback applications, installed interrupt
registrations, indirect calls and atomic accesses. A refusal can break a
previously accepted native build. Publishing Psi for inspection remains
possible. The native check does not change strict v6 source acceptance.

## Mathematical scope

[PsiNativeInput](PsiNativeInput.lean) proves that the first refusal cannot
be lost, every unhandled tag forces rejection and the neutral rule passes
automatically. For nonempty provider-independent inputs the check implies
serial admission. Every execution in that serial model excludes internal
blocking and reentry. The theorem does not apply directly to a native CPU.

[The Lean reader](PsiNativeInputCheck.lean) checks the Rust discriminator,
including all 256 possible ordinary tag bytes and its typed alternatives.
The [source hashes](PSISYNC-NATIVE-INPUT.sha256) flag changes to the scan
or either integration point. Review still has to establish walker
completeness, compiler correspondence, package and component selection,
host contracts and preservation through optimization, emission, linking
and execution. A boundary call passing this screen has no independent
PSISYNC provider proof yet. The native family stays outside the end-to-end
v6 count.

With the compiler configured as in [hosted admission](PSISYNC-HOST.md#reproduce),
the synchronization suite checks positive and negative source and saved
builds on Linux x86-64. It uses the newly issued manifest for each saved
build and checks that no executable appears after an atomic refusal. It
also rejects four changes to the discriminator.
