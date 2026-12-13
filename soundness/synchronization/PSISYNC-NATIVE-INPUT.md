# Ordinary Rust interpreter and native input admission

A source build used to skip the saved program policy check, and components
can be compiled separately. A report on the root could therefore miss a
dependency. The Rust driver now screens the immutable Psi input for both
source and saved products before native lowering. This includes shared
test cohorts. Each newly emitted component gets its own scan before
lowering. Reuse still depends on the component cache's identity checks.

The raw Rust interpreter uses the same discriminator and walker as the
native driver. The direct start and instance invocation paths pass the
selected root. Their private wait diagnostics retain precedence. A
failed check cannot populate the instance's cached progress decision.
A unit test exercises a fence in memory, from decoded bytes and on two invocations of
the same instance, even with producer trust. Inspection and publication
are still possible before execution.

An ABI calling policy may share an artifact with the user program.
Screening the atomic program during policy evaluation prevented the
compiler from reaching the actual program check. For a separately
selected interpreter entry, a second rule can establish isolation.
It recomputes and checks closure from the exact installed root, including
direct calls, no-normal transfers and cleanup actions. It rejects all
global effects, all unknown rows, missing targets and any provider,
indirect dispatch, exit or synchronization operation in the closure.
The alternate rule cannot admit the default root or authorize native
lowering. A later invocation has to qualify at its own entry.

The [ordinary projection](PSISYNC-V6.1.md) visits the whole module,
including dormant bodies and global obligations. When a cohort or export
has no default entry, the driver uses a member of the execution scope for
the module membership check. The scan never prunes by reachability.
The existing driver remains responsible for entry selection and identity.
The following table describes the full module screen.

| Input row | Result |
| --- | --- |
| Ordinary computation | Passes this check |
| Typed may-block declaration | Passes, subject to checking the actual calls |
| Typed atomic access | Requires legal ordering, existing progress checks and backend obligations |
| Typed computed call | Requires a nonempty catalog with every descriptor targeting a local machine |
| Boundary call or process exit | Still requires provider and authority checks |
| Any other nonzero tag | Refused, even when the same tag also identifies a declaration or a call |

This rejects actual suspension, callback applications, installed interrupt
registrations, unclassified indirect calls and fences. A refusal can break a
previously accepted native build. Publishing Psi for inspection remains
possible. The native check does not change strict v6 source acceptance.

## Mathematical scope

[PsiNativeInput](PsiNativeInput.lean) proves that the first refusal cannot
be lost, every unhandled tag forces rejection and the neutral rule passes
automatically. The local theorem leaves computed calls to the hosted
closure argument. For nonempty provider-independent inputs the check implies
serial admission. Every execution in that serial model excludes internal
blocking and reentry. The theorem does not apply directly to a native CPU.

`hosted_passes` proves that repeating this check at interpreter entry
preserves every hosted admission for the same typed rows. An untyped
nonzero tag receives fact 255 even in a dormant body. Only typed calls
and exits can use a provider fact. This implication is one-way. The
shared input screen alone cannot authorize a hosted installation.

For the alternate entry, `isolated_local` proves that every machine
reachable by any finite chain of calls contains only local steps and
declarations. `isolated_safe` gives the corresponding serial execution
result. The live set can be any candidate. Its closure must pass the
check. As with hosted execution, the correspondence of the Rust edge
iterator to actual invocations is a trust assumption.

[The Lean reader](PsiNativeInputCheck.lean) checks the Rust discriminator,
including all 256 possible ordinary tag bytes and its typed alternatives.
It compares the six access forms to the serial tags, checks the ordering
guard and requires the interpreter's local backing check. A raw nonzero
tag cannot supply a typed access. The scalar backing check belongs to
interpretation. Native lowering still depends on the target's atomic
implementation and the progress analysis of the input program.
The [source hashes](PSISYNC-NATIVE-INPUT.sha256) flag changes to the scan
or an integration point. Review still has to establish walker
completeness, compiler correspondence, package and component selection,
host contracts and preservation through optimization, emission, linking
and execution. A boundary call passing this screen has no independent
PSISYNC provider proof yet. Raw hosts remain responsible for provider
behavior. Ordinary hosted execution additionally requires
[installation admission](PSISYNC-HOST.md).
Both Rust families stay outside the end-to-end v6 count.

With the compiler configured as in [hosted admission](PSISYNC-HOST.md#reproduce),
the synchronization suite checks positive and negative source and saved
builds on Linux x86-64. It uses the newly issued manifest for each saved
build, requires publication for a typed local exchange and checks that
no executable appears after a fence refusal. Mutation controls cover
the discriminator, typed access mapping, ordering and backing guards.
