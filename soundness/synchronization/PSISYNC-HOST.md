# Ordinary hosted Psi admission

> This document describes the earlier host. For Omega `e2211d315f2`
> see [ordinary and strict entry points](PSISYNC-HOST-SPLIT.md).
> Ordinary execution can now return an empty, uncertified dispatch.

A source build can select providers that a saved image lacks. A successful
publication or an earlier launch cannot authorize a new installation.
After the [reporting census](PSISYNC-V6.2.md), the Rust runtime now checks
the final installation before invoking the guest. No command-line option,
retained file, observed trace or developer-supplied certificate is needed.

## Execution boundary

The branch profiler uses the same receiving-host and invocation checks as
streaming and captured execution. It enables branch counting on the work
meter only after preparing the checked invocation.

The check runs inside the common hosted invocation loop. It covers streaming,
retained and sliced execution, source and saved requests, case inputs and
prepared test images. The receiver checks the existing entry and provider
authorizations first. An authorized test selection can supply an entry for
an image with no default entry. Its free unit signature, artifact identity
and agreement with the installed machine are required. This changes only
the root used for the check. All bodies and global obligations are visited.

1. On the direct and streaming installation routes the host reconstructs
   the supplies from the receiving request. This includes its provider
   selections, entry policy, target and host imports. The embedder may
   supply linked code layouts, which the admission function rechecks.
   Any difference between the reconstructed and supplied installations
   stops execution. Shared test cohorts instead derive the entry from
   their own prepared installation.
2. The host checks that the interpreter uses the closed module and compares
   all canonical semantic bytes with the request. Debug information plays
   no part in execution.
3. It visits the installed module and the actual provider choices. Any
   unsatisfied global obligation fails. The host computes a candidate set
   from the installed entry, then checks the entry, unique nonzero machine
   IDs, nonempty rows, existence of targets, closure and the
   [row policy](PSISYNC-V6.2.md#what-is-checked). A call to an uninstalled
   import is permitted only outside that closed set. Before releasing the
   instance the host independently rebuilds the bodies from the requested
   artifact and the actual bindings. It compares all rows and call edges
   in order. Each boundary ID and call kind has one resolution.
   Every local provider must be published for that very boundary.
   Substituting a different machine and updating the graph together
   cannot satisfy this requirement with an unrelated machine.
4. The checked owner consumes the instance. The loop can invoke and resume
   only this instance. It has no operation for replacing code or rebinding
   a provider. A fresh launch constructs a new owner.
5. The host can retain a diagnostic copy of the rows. A refusal may leave
   a published program on disk. Its presence is no evidence of admission.

An installation can retain a host selection for another member of the
same test cohort. A selection alone cannot serve a call. Fact 253
requires no adapter, demand, clock, numeric, descriptor or completion
binding. Only an absent selection or a host selection is eligible. The
closed set must exclude every caller of that slot. `dormant` proves these
conditions for the residual dispatch branch. Conflicting provenance
(247–251) and bound but unreviewed adapters (252) always fail.

Tag 38 with
fact 6 requires a successfully bound built-in IEEE arithmetic adapter.
The host records the slot only after signature checking and binding.
An ambiguous slot fails. A name, a numeric-looking signature or a generic
foreign adapter cannot establish this fact. `numeric_refines` maps scalar
and aggregate replies to continued local execution, and a trap or rejection
to completion. The implementation contract excludes guest callbacks,
internal waits and parked numeric operations.

Tag 38 with fact 8 identifies a bound clock poll. The dispatcher checks
the selected operation after ABI admission. It records the slot only
after binding succeeds and rejects conflicting adapter identities.
Other clock operations do not receive this fact. The poll rejects a
nonzero descriptor count, a negative delay and any duration that cannot
be represented as unsigned 64-bit nanoseconds. It uses a nonblocking
attempt to obtain the clock. A busy or poisoned clock causes refusal.

`duration_exact` proves the accepted operand range and conversion.
`timer_refines` covers refusal, simulated time, host time and a finite
host budget. Only a live clock can wait externally and a limited clock
must have enough time remaining for the requested delay. A host may
delay completion indefinitely. This check does not imply termination.

Tags 71 through 75 with fact 9 identify load, store, swap, compare
exchange (including the single-attempt form) and read-modify-write.
Only the typed instruction with a legal ordering can supply this fact.
After resolving the access and before reading or staging a write, the
interpreter requires a local scalar. It materializes a zeroed field's
overlay first so the check sees the same backing that the write will use.
A missing or host-backed cell fails at this point. Publication alone does
not establish the backing of a future reference.

`access_exact` characterizes successful transfers on resolved scalars.
A failed comparison carries the observed value and leaves the slot alone.
`access_refines` and `atomic_successor` put each outcome, including
refusal, in the installed execution relation. Scalar arithmetic is
abstract. This argument covers a serial interpreter with no concurrent
mutation during an instruction. It makes no claim that a retry loop
finishes or that native atomics implement a particular memory model.

Tag 111 with fact 10 identifies a call through a local machine value.
The input screen requires a nonempty descriptor catalog whose targets
all belong to this module. Every descriptor target becomes live at the
first reachable computed call. Closure then follows direct calls,
provider transfers and further selections. A dormant body reached through
any of these edges can no longer contain an unbound import.

`catalog_successor` covers any descriptor index, including an invalid
index or failed contract check. The checker compares the ordered catalog,
including repetitions, with the one in the installation. The argument
requires the interpreter to select only from that immutable catalog and
to trap on a failed lookup.

The hosted profile rejects fences, actual suspensions, component providers,
unresolved indirect calls and unknown effects, including in dormant code. The
[restricted v6 entry](PSISYNC-V6.md) still accepts its proved local atomic
programs. Native code execution, raw interpreter embedding, unhosted
provider sessions and the self-host compiler have separate obligations.

## Scope of the proof

[HostedAdmission](PsiHostedAdmission.lean) proves that the finite policy
refines [Serial.validate](PsiSerialDispatch.lean) for any proposed live set.
The checked closure, independent of the traversal algorithm, excludes
uninstalled imports on every call path. A closed neutral program with
zero origin facts is admitted automatically. Unsupported rows and byte
mismatches prevent preparation.

[HostedExecution](PsiHostedExecution.lean) models a call stack over the
installed bodies. It can choose any row of the current machine, transfer
to any of its callees, recurse, return, pause, resume or wait externally.
The transition rules never consult the proposed live set. The following
results hold for every schedule in this model.

- `launch_iff` characterizes launch by exact bytes, selected root and the
  installation check. `execution_admitted` recovers these from execution.
- `stack_refines` proves every pending frame is reachable from the root
  and every execution has a corresponding serial execution.
- `hosted_deadlock_free` excludes internal blocking and guest reentry.
  A descriptor may wait externally forever. There is no termination,
  fairness, starvation or livelock claim.

[The link checker](PsiHostedLink.lean) instantiates the ordered publication
with the table supplied by the host. Each `layout` record identifies
one machine, its first row and its direct callees. Each `slots` record
identifies a boundary and whether the corresponding row is a call or a
completion. The `offers` field lists the executable's boundary and
candidate machine pairs when slots and candidates are both present.
The optional `catalog` lists all computed targets in order.
The dispatch `bindings` table gives exactly one fact and local target for
each distinct slot. Zero target means no guest transfer. Only the
installed host can identify its winning adapters. No retained report
can be supplied to the ordinary launch path as authorization.

- `exact_link` proves equality of the images, entry and reconstructed
  bodies, with a valid resolution for every published boundary.
- `site` and `edges` prove preservation of each occurrence, every direct
  call and every selected local target. An existing direct edge cannot
  discharge the separate provider obligation.
- `selected` and `unoffered` require a matching published candidate for
  every local target. The host still chooses among multiple candidates.
- `neutral` establishes admission of a closed, neutral installation
  without a provider table. `certified_safe` gives exact image, root and
  body correspondence and a launch. Every schedule of the hosted model
  excludes internal blocking and guest reentry.

The [Lean source reader](PsiHostedAdmissionCheck.lean) checks the Rust
decision table, the private invocation owner and selected admission
clauses. It checks the comparison with the receiver's supplies and
that the caller prepares the instance before
its first quantum and invokes the same owner after replenishment.
The five-input replay
also compares the entire supplied envelopes and checks the selected root.
It relies on the inspector for the publication and on the installer for
the binding table. Editing a retained projection and its accompanying
evidence together is outside this diagnostic's trust boundary.

## Trust ledger

The [v6 source register](PSISYNC-V6.md) still covers 3 restricted operations,
1 of 6 complete families and 8 trust groups. The hosted result covers part
of a second family. Count the following additional implementation contracts
separately when relying on that result.

| Boundary | Required property |
| --- | --- |
| Extraction and installation | The decoder, walker and binder supply the complete actual bodies, global obligations, implicit calls, selected entry and winning adapter identities. |
| Rust admission and toolchain | The compiled gate implements the checked decision and retains exclusive ownership across all hosted resumes. The supplied executable corresponds to the reviewed sources. |
| Interpreter and host | Concrete instructions, transfer and cleanup paths refine the projected steps. Atomic projection must identify the exact backing and preserve it through the local transfer. Numeric dispatch must return only the modeled outcomes. A timer must run the reviewed poll handler with private clock state and no callbacks. Bound descriptor I/O cannot wait for internal work or reenter the guest. Process exit stays in its isolated domain. |

The [review manifest](PSISYNC-HOST.sha256) flags changes to sixteen Rust files
at the admission boundary. It is a review aid. It cannot verify the compiler
binary or detect omitted effects upstream. The source-to-executable
preservation proof and language-wide mandatory admission remain open.
No project axioms were added.

## Application binding check

With Omega `7942a508d86` on Linux x86-64 the ordinary psi-sync-runner
launch installed 6,140 rows across 243 machines. The host resolved eight
distinct slots, including two local calls and a local completion. These
three resolutions account for twelve sites. The 2,476,698-byte retained
image matched a separate publication in the same checkout. A second
launch with a one-unit budget and different input produced identical
installation evidence. The Lean checker rejected a call changed to a
completion. A standalone saved launch failed before execution because
it had no console providers. The test does not grant new authority to
the saved executable.

After the decoder update, Omega `17ffc9d1232` admitted the same runner
with 6,142 rows and eight bindings. Its 2,480,074-byte image matched
both the fresh publication and the separate corpus build in that checkout.
Two local calls selected machines 5 and 6 for boundaries 4 and 5.
Boundary 8 selected machine 9 for completion. Removing any one of
these three candidates caused independent replay to fail. The receiver
still required the two descriptor bindings and isolated process exit.
Two unbound slots occurred only in unreachable helpers.

## Installation measurements

The [per-source inventory](PSISYNC-HOST-workloads.tsv) separates
publication, hosted admission and bare reload on Linux x86-64. The
arithmetic census used Omega `b0dd6462c24`. The timer census used the
code in `66129d21589`. The local atomic census used `3873eaeae80`.
The refresh at `b8171684c03` included the
[compiler request decoder](PSISYNC-V6.2.md#compiler-request-products).
The compiler root retained its earlier publication failure under the
12,500,000 KiB address-space limit. That result says nothing about the
program's safety.

| Corpus | Inputs | Initial direct | With arithmetic | With timers | With local atomics | With catalog calls | Direct and saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Applications | 4 | 3 | 3 | 3 | 3 | 3 | 0 |
| Programs | 387 | 185 | 259 | 270 | 271 | 276 | 42 |

All 185 initial direct passes survived the arithmetic extension. Of
the 259 then checked directly, 42 passed on reload and 217 lacked
providers. The timer extension retained all 259 and added 11, including
two algorithm visualizations, five rendering programs and four simulations.
All 11 still lacked providers on reload. The local cell check retained
all 270 and added `systems/atomics_cross`. Its full invocation returned
the expected 70. The 4,650 installed rows matched a separate publication.

Omega `7942a508d86` retained the 271 direct passes and added
`simulation/traffic_light` and four of its controls. The unrestricted
traffic light run exited with the expected status 70 after four advances.
The 4,647 rows and selected catalog matched an independent publication
of the same 2,564,035 bytes. A control may have an intentionally wrong
application result and still pass synchronization admission.

Of 387 samples, 276 (71.32%) passed direct admission and 42 (10.85%)
passed both checks. The other 234 direct passes lacked providers on reload.

Among the 111 remaining programs, 92 failed compilation, two failed
inspection and nine could not prepare an invocation. A second run of
those nine identified five without a unique checked target entry and
four without a trusted host implementation (three audio samples and
one GUI sample). The ledger keeps the earlier arithmetic run's broader
classification. The eight admission refusals comprised six unclassified
provider bindings, one boundary with synchronous
entries and one rejected calling policy. That last sample,
`terminal_suspend_markers`, now fails before a saved image is available.
Resolving the first refusal may expose another.

The independent replay on Omega `17ffc9d1232` preserved every direct and
saved classification in the 391-record inventory. A separate publisher
produced 298 images. Inspection yielded 296 reports and two failures.
Every retained image in this run matched the corresponding publication
byte for byte. The three applications and 276 samples that passed direct
admission also passed the local provider candidate check. The compiler
root still uses the earlier memory-limited publication result.

The three directly checked applications were construction, ocreq and
psi-sync-runner. None had the necessary providers on bare reload. The
runner and ocreq also passed unrestricted invocations with independent
byte and entry comparisons. No application or program sample receives strict
v6 source credit from these measurements.

## Reproduce

Set OMEGA to the matching Omega tree and PSISYNC_OMEGA_BIN to its built
Rust compiler. Start with the [ordinary publication census](PSISYNC-V6.2.md#reproduce).
Choose new output directories.

```sh
python3 -B verify_soundness.py --synchronization "$OMEGA"
python3 -B verify_soundness.py --psi-corpus "$OMEGA" reports
python3 -B verify_soundness.py --psi-installations "$OMEGA" reports installations
```

The synchronization suite also compiles the self-host Psi producer and
interpreter parity groups with ordinary test selection and requires every
planned case to agree on Psi and native. The checks include the five tests
that previously failed because a shared image retained host selections
for an unrelated entry.

The installation inventory verifies the source roster and report maps.
It requires ordinary positive and negative controls, then runs each
reported input with one unit of work, empty stdin and a read-only empty
guest directory on Linux x86-64. It attempts a saved launch whenever the
first request retained an image, even on refusal. It rejects a changed map,
a substituted image, an inconsistent entry or a failed independent check.
Both probes compare every retained image against the independent
publication kept by the census, including on a refusal. Use the same
checkout and target for both commands. Older inventories lacking the
`images` directory must be regenerated. The runner test also checks
the complete decoder output in an unrestricted run. It independently
removes each selected local candidate and requires replay to fail even
with the installed graph and executable bytes unchanged.

Each TSV keeps the first publication outcome and both launch results.
The JSON summary counts each first rejection once, in order of publication,
direct invocation and saved invocation. Separate percentages for direct,
saved and paired checks all use the entire input roster as denominator.
A missing provider on reload cannot obscure an earlier direct refusal.
The `since_baseline` field in `installations.json` compares direct and
saved results against the inventory by source path. Added and removed
paths are separate from gains and losses on shared paths.
A checked installation establishes neither application completion nor
source-level admission. Missing providers, pre-installation failures,
timeouts and absent reports never count as successful checks.
