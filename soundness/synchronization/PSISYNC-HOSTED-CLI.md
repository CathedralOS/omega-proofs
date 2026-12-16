# Hosted Omega CLI and internal deadlock

The ordinary [Omega CLI](https://github.com/CathedralOS/Omega/tree/cefd9420bd2e89d5c2e359579d6aca8a52b07f1d/source/application)
qualifies on **one of two compilers** for the pinned Linux x86-64 Psi
profile. Rust passed the [fresh workload check](#qualify-the-ordinary-rust-workload)
for direct execution and authorized saved execution. The self-host
compiler remains open. This result depends on the [Rust projection and
host contracts](#why-the-receiver-check-is-mandatory-in-the-rust-model)
and applies only to this approved image, release and receiver.
[Construction](PSISYNC-CONSTRUCTION.md) remains a separate historical
regression. Its Linux console certificate cannot authorize the CLI.

A compiler earns coverage when it builds the program normally and both
direct and saved Psi launches must check the same executable, entry,
dependencies and installed providers before the first step. Every permitted
execution must refine the proved model, including blocked states. The
theorem must exclude internal deadlock under explicit host assumptions.
Successful runs alone count only as working launches.

## What the checker knows

[CliBuild.exact](PsiCliBuild.lean) checks the exact bytes of four regular
files against a single set of declarations. The checker never evaluates
the Build or follows a file name from it.

| File | Obligation |
| --- | --- |
| `build.omg` | The interpreted Build selects `product.omg` after adding the bundled system dependency. |
| `product.omg` | The product is `omega`. Preserve all 49 path dependencies in order, 13 system service requests, five filesystem dependency permissions, six target selections and six bindings to `entry_start`. |
| `main.omg` | Every one of the eleven distinct entry services was requested. Preserve the blocking call to `app::run`. |
| `project_build/host_target.omg` | Each selected type has its exact body returning a distinct named profile constant. |

[CliBuild.changed](PsiCliBuild.lean) excludes any different input after
one matched. Even a formatting change requires a fresh review. The check
does not read the transitive dependency bodies, resolve the constants,
verify Build evaluation, infer all blocking calls or inspect an installed
provider. It grants no service.

The reviewed product uses the relocated CLI packages, wire codecs,
type records and package capture code. The filesystem dependency
requests five specific permissions also declared by the entry. The [controls](PsiCliBuildCheck.lean)
reject individual former paths, the old host import and three earlier
layouts even when the requested services agree.

[Four Linux service programs](PSISYNC-CLI-PROVIDERS.md) have matching
direct and authorized saved installations under the Rust compiler.
All four pairs passed the independent provider check. They exercise
indexed arguments, stderr, metadata queries and a page-backed byte
buffer. They share a proof for every modeled schedule. The
[argument cursor](PSISYNC-ARGUMENTS.md) and
[page ledger](PSISYNC-PAGES.md) retain separate lock proofs. The
full application requests more services and has its own machine graph.
No execution family gains end-to-end coverage from these service tests.

[CliBuild.insufficient](PsiCliAdmission.lean) proves that **every**
currently accepted `ServiceAdmission.check` plan omits nine services
declared by this entry. They are `ProcessArguments`, `StandardError`,
`FilesystemContentRead`, `FilesystemContentWrite`, `FilesystemMetadataQuery`,
`FilesystemMetadataMutation`, `FilesystemNamespaceMutation`,
`DirectoryEnumeration` and `OsPageMemory`. A smaller console profile
cannot discharge these obligations. The product also requests
`StandardInput` and `TimeHost` outside the entry list. The
[service plan](PsiCliPlan.lean) keeps those two requests outside the entry's permissions.

## Service contract and limits

[CliServices.coverage](PsiCliServices.lean) accounts for the nine missing
names using 32 Linux x86-64 methods. They comprise three argument calls,
one stderr write, two page calls and 26 filesystem calls. Some have
multiple permissions. Others, including both close operations and file
locking, declare none. A method with no declared permission can still
wait. The [source check](PsiCliServicesCheck.lean) compares the SDK's
filesystem declarations and bindings with 24 Rust filesystem operations
and two descriptor operations. It checks the provider selections,
the argument, page and stream declarations, the time methods and the
exit primitive. It exercises 39 source edits and 19 invalid plans.

The model distinguishes ownership of an open file description from
ownership of a descriptor number. For every set of other holders,
an exclusive nonblocking request with flag 6 conflicts exactly when a
different description holds a lock. The modeled conflict returns
`WouldBlock`. The package recovery branch rechecks the lease and file
identity, requires acquisition for `Locked`, and closes the descriptor
on failure. A successful close after contention can yield `Busy`.
The source checks follow flag 6 through the SDK wrappers. The plan
allows nonblocking shared and exclusive requests and unlock (5, 6, 8).
A blocking flag, unknown flag or absent operand fails. This does not
change the argument cursor's leaf mutex or prescribe contention failure
for any other service.

[CliPlan.exact](PsiCliPlan.lean) proves the partition of 13 requests and
11 entry permissions for the reviewed product. For any accepted list of
service sites it requires equal published and installed tables, unique
nonzero slots, the exact method, expected fact and completion bit, and
the correct stream descriptor where applicable. [CliPlan.all_runs](PsiCliPlan.lean)
excludes internal blocking and reentry in the serial model under the
[external descriptor contract](PsiSerialDispatch.lean). The environment
may wait outside indefinitely, but cannot call the guest or depend on
another guest worker. This establishes neither termination nor fairness.

[CliSlots](PsiCliSlots.lean) connects the two existing provider
checkers to the seven external slots of the four service programs.
It compares each complete table and checks the external projection in
the correct program scope. The sealed byte operations stay local.
Direct and authorized saved replay require this comparison in addition
to the existing image, roster, provider and code checks. The plan's
catalog of possible methods cannot enable an inactive probe slot.

The full CLI still needs independent extraction of its actual sites,
operands, descriptor provenance, aliases and provider implementations.
In particular, the plan checker takes the site list and installation as
inputs. Its synthetic controls do not demonstrate that these inputs
describe the full application. Source recognition and file pins are
review aids under a stable-checkout assumption. They do not prove Build
evaluation, the Rust or self-host implementation, atomic file reads or
the identity of a supplied compiler binary.

## The CLI publication and the host installation

The [Rust build at 0c06361](https://github.com/CathedralOS/Omega/tree/0c06361852289de8c48bc051a4701c37a369c587)
published 185,908,683 bytes from 994 source files for Linux x86-64.
[Manifest.read?](PsiManifest.lean) reconstructed the 34-byte semantic
identity and 32-byte manifest. The manifest matched the compiler's
`9253ad72c49a185b161cb724fbbdf7977a9fce9e3cea9bd19684e551c2abca10`.
The independent receiver used a separate application, the same SDK,
the CLI's 13 system service requests and an approved Linux package lock.

[CliProduct](PsiCliProduct.lean) recognizes two reviewed layouts. Size
selects a candidate. Both the semantic identity and manifest must match
that layout. The checker reads the entry, 69,894 or 70,814 identities,
boundary count of 461, selected records
and repeated signature references from the semantic section. It compares
the lock's complete requirement strings with the identity table. Each
matching Linux import needs an explicit classification, even when the
entry never calls it.

| Linux requirements shared by the publication and the approved lock | Count | Disposition |
| --- | ---: | --- |
| Filesystem, process arguments, output streams, page memory | 35 | Exact callable, service schema, package and syscall match the entry catalog |
| Standard input | 2 | Both declarations may block. Neither has an entry grant |
| `PosixErrno::slot` and `PosixCanonicalLibc::resolve` | 2 | Exact mapped libc contracts at 330 and 345. Neither can supply a syscall proof |

[CliProduct.mapped_exact](PsiCliProduct.lean) requires the exact callable,
schema and one unique Linux binding for each mapped libc method. For
`__errno_location` it requires glibc 2.2.5 and a zero-argument callable.
For `realpath` it requires glibc 2.3 and distinct shared input and mutable
output arrays of 4,096 bytes. Both symbols must come from `libc.so.6`
and the reviewed package. The checker compares the publication and lock
to these contracts independently. Changing both sides to agree on the
same substituted ABI still fails. This does not authorize a call into
process libc.

This accounts for 39 names. It establishes neither which sites execute
nor which adapters a running VM installs. The diagnostic comparison
uses the host's independently selected lock, a stable image and the
collision resistance of the reviewed commitments. It does not prove
offset selection for another layout. Its success issues no ticket.

| Ordinary route tested on that build | First refusal |
| --- | --- |
| Direct `run --keep` with the default directory mapping | No trusted implementation for boundary 330, glibc `__errno_location`. The private filesystem adapter requires a different namespace |
| Artifact inspection and saved `run --keep` with receiver authorization | `commands/format.omg::format_single_file`, block 18, operation 31. Semantic validation could not establish the routed prerequisites of a value transfer |
| Reviewing the CLI itself as a package-manager project | Public `ExpressionTable` includes the private `expressions::PATH_MEMBER_CAPACITY`. The separate test receiver does not repair that package |

### Reopening the original image

[Omega #18814](https://github.com/CathedralOS/Omega/pull/18814)
fixed the routed value-transfer prerequisite. A newer reader reopened
the original image without rebuilding it. Its control listing has
10,878 machines and 571,395 synchronization rows, including 1,054
boundary calls and 68 completions. Neither relaxing transfer checks nor
changing the source of `format_single_file` was necessary.

[Omega #19059](https://github.com/CathedralOS/Omega/pull/19059)
adds confined Linux directory adapters for both libc imports. The
resolver returns a guest path. The two adapters share an invocation's
error cell and never issue an unrestricted host `realpath`. With those
adapters alone, the ordinary direct and authorized saved launches
both reached machine 605 and refused a live unresolved call (tag 38,
fact 253). Its workspace uses a typed `Run`. The interpreter handles
these operations before host lookup. Serial admission must validate the
same sealed contracts and the identity of the installed storage resolver.

[CliRuns](PsiCliRuns.lean) reads all 34 reviewed Run declarations
at boundaries 207 through 240 in this publication. The checks compare
the operation, element and placement, access mode where applicable,
and repeated signature references. [CliProduct.local_runs](PsiCliProduct.lean)
requires each to occur exactly once in the binding table as a local call
(fact 12, target zero). A completion, guest provider or missing method
cannot supply that binding. The local result theorem assumes that the
installed storage operation implements `Serial.LocalReply`. It does
not verify the Rust heap, establish pointer identity from a file, or
authorize a launch. The hosted edition adds the production checks below.

The [patched host](https://github.com/CathedralOS/Omega/tree/cefd9420bd2e89d5c2e359579d6aca8a52b07f1d)
ran the original saved CLI with `--help`, a separate receiver and no SDK
in the image directory. The executed image matches the publication byte
for byte (SHA-256
`58f5fcfcc39c0114675287a84a6019229e43721dcf37d28e9c2f25718e030bee`).
The retained installation contains 422 distinct bindings. The entry
reaches 9,337 machine bodies in the projected graph. Reachability here
uses all possible outgoing edges, independent of the help command's trace.

| Installed class | Slots | Check |
| --- | ---: | --- |
| Local providers | 82 | 81 ordinary calls and one completion. Preserve declared candidate edges and completion requirements. |
| Confined descriptor operations | 19 | Includes 330 and 345. Both calls occur in live bodies. |
| Synchronous host operations | 5 | Check the three argument and two page methods against the service catalog. |
| Numeric primitives | 58 | Require the exact numeric declarations and installation. |
| Sealed storage | 34 | Require the exact local Run bindings with no guest target. |
| Host completion | 1 | Match the public requirement for each exit site. |
| Absent | 223 | Only in dormant bodies. Includes both ungranted input methods at 333 and 335. |

[CliNumeric](PsiCliNumeric.lean) reads toolchain-owned scalar conversions,
square roots and arithmetic directly from the publication. It compares
the exact callable, 24-byte intrinsic including rounding and precision,
argument order, scalar types and result. Its local step result assumes
the numeric adapter returns a local reply. It does not prove IEEE
rounding correctness. These slots do not come from the Linux package.

[CliSnapshot](PsiCliSnapshot.lean) checks the ordered machine directory
for each layout. Both name tables exceed the ordinary reader's
65,536-entry limit. Keep that bound for other images. The CLI reader
first requires the exact section sizes, vocabulary, entry and identity
count, then reuses the ordinary metadata and evidence checks. It compares
the retained bytes, identity and receiver receipt with the independently
approved publication and lock. Every installed external class must have
a reviewed key, method and effect or be a checked completion. No additional
slot can claim the numeric or local storage effect.

[CliBinding.at_pc](PsiCliBinding.lean) checks a proposed full dispatch
against the machine, block and instruction index of every external
slot, including repeated and dormant occurrences. It retains completion
bits and checks method identity, stream and nonwaiting lock flags.
`all_runs` transports the existing universal VM result to a checked
product with the same bytes, identity, root, code, candidates, descriptors
and table. The premises include a mandatory certificate, validated
lowering and independently supplied operand and installation evidence.
A matching saved installation does not supply the missing source,
operand, descriptor provenance and host implementation proofs. In
particular, the snapshot check consumes the inspector's report, control
and the host's captured dispatch and lowered instructions. It relies on
faithful extraction, accurate capture, immutable inputs and an independently
selected pin. It cannot turn retained files into a pre-execution gate.

### Ordinary Rust launch pair

The same patched release compiler built and ran the CLI directly from
`source/application/build.omg`. A separate directory with the approved
receiver reopened the resulting 190,137,185 bytes (SHA-256
`d891b0d57f3a4dd27a74f0ffb232d9d5417836af2de61496e8b298a21e450b4a`).
Both `--help` invocations exited successfully with identical 5,630 bytes
of guest stdout and empty guest stderr. The compiler emitted an unused
import warning during the source build. These two launches establish
compatibility. The pre-execution proof below establishes the receiver
property.

| Checked publication | Machines | Active bodies | Synchronization rows | Boundary calls | Completions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original saved | 10,878 | 9,337 | 571,395 | 1,054 | 68 |
| Direct and saved | 11,024 | 9,483 | 581,203 | 1,067 | 68 |

The pair check compares the complete program, 66-byte identity, dispatch
and VM code with [Receiver.check](PsiReceiver.lean). The direct directory
must be separate and have no receiver receipt. The saved receipt must
be exactly the common identity followed by the independently approved
32-byte lock digest. Neither stdout nor observed events enter this check.
Both publications have the same 422 binding rows. Each must pass the
graph, candidate, completion, mandatory admission and VM comparisons
against its own entry and instructions.

[CliSnapshot.grant_iff](PsiCliSnapshot.lean) connects all 39 Linux
methods to the active bodies of that graph. A callable import must have
its exact provider class precisely when a live body calls it. An unused
method needs a single absent binding. An exit cannot enable a call.
Neither ungranted input method may be active. Both installations have 24
active Linux imports, including the two mapped libc operations.

[CliFlock.nonwaiting](PsiCliFlock.lean) checks the scalar operand of the
Linux file lock directly in the authenticated program. The active wrapper
computes a signed i32 constant in operation 5 and passes value 3 as
the second scalar argument of operation 6. In both layouts the value is
6 (exclusive and nonblocking). Guest slot 143 selects machine 302.
Two calls forward the pair of scalar arguments before the final call to
slot 327. The checker decodes all four complete bodies and compares them
with the control listing. It requires the exact incoming calls in active
bodies, rejects an additional provider route or computed catalog, and
excludes waiting for every open file description and every set of lock
holders in the model. Blocking constants 1 and 2 in dormant wrappers
cannot justify a live call. This result still relies on correct SSA
argument passing, the reviewed body locations and faithful realization of
the Linux adapter.

Before and after paired replay the driver checks the four Build and entry
declarations and [15 Rust launch inputs](PSISYNC-CLI-LAUNCH.sha256).
These include serial capture and invocation, typed storage contracts and
dispatch, the mapped host adapters, the routed transfer test and all three
production files changed by #18814 for private payloads. That fix keeps a
membership fact across an unknown call only under the applicable privacy
conditions. In particular, the new wholly owned case requires independent
storage, typed memory, no native write reach, an unexposed root and a
plain owned shape. It cannot excuse an actual store. [The Rust source check](PsiHostedAdmissionCheck.lean)
requires the same sealed classifier at both decisions, the installed
resolver, no competing supply and the ownership-preserving invocation
loop. The historical byte-run review keeps its original predicate.
The launch inputs matched the [squash commit](https://github.com/CathedralOS/Omega/commit/7b9cda8ef28e472aaf9d38a7ee42f538ae43f229).
The CLI images cover the specified build revisions only.

### Receiver source review

The [receiver inventory](PSISYNC-CLI-RECEIVER.tsv) reconciles every
[historical input](PSISYNC-CLI-HOST.tsv) at the Rust launch revision.
222 paths match and 57 changed (28 Rust and 29 Omega). Rows 168–170
belonged to the duplicate saved-Psi pipeline removed by
[Omega #18998](https://github.com/CathedralOS/Omega/pull/18998).
Require the old directory to be absent, the canonical Build and caller
(rows 163 and 167) to match, and the surviving regression to match at
`saved_psi_pipeline_test.omg`. The two shared successors count once.
With two more fixtures and twelve support files this gives 294 inputs.

| Inventory rows | What changed and what the review retains |
| --- | --- |
| 2, 3, 110, 114 | Test budgets and cohort exit demands. The execution path still propagates failed preparation. |
| 13, 14, 29, 84, 89, 94, 103, 104, 111, 112, 116, 138, 217 | Visibility, test helpers and unused wrappers. Check numeric installation and the serial decision at the remaining production callers. |
| 38, 109, 121 | Typed claims and storage dispatch. Require caller checks for empty plans, local claim handling for tags 125 and 126, and the sealed resolver before capture. |
| 106, 131 | The arena can activate backing bytes lazily. The backing allocation grants no authority to select a provider. |
| 151, 153, 155, 245 | Build imports and parsed positions. Keep the reviewed import inventory, capture and proof limits. |
| 154, 156–158, 240, 249 | Command snapshot and range handling. Check the manifest, target and publication verdicts on the new paths. |
| 163, 166, 192, 198, 207 | Package and test group membership. Follow the canonical Build and two additional fixtures. |
| 164, 167 | Batched emission. Require the pending and terminal checks, entry lookup and saved-Psi regression. |
| 183, 187, 189, 190, 195, 201, 203, 205, 206, 278 | Evidence fingerprints, checked scratch and site reset. Require the full synchronization section and matching steps before crossing into the native driver. |
| 202, 204, 218, 220 | Indexed transfers, side tables and streaming. Follow the transfer lifetime and section 6 checks. |
| 222, 224, 280, 281 | Mapped filesystem isolation. Retain the confined libc adapter checks. |

Both the independent preflight and the paired replay require this whole
edition plus the 15 launch inputs. A workload review picks one complete
edition by the serial implementation. There is no retry on a failed check.
The historical edition still exercises 251 output mutations. The receiver
edition exercises 262, with five package inventories, nine fixtures, 103
dependency entries and 45 test groups. Reproduce the file checks with
`python3 -B -m soundness.synchronization.psi_cli_host_test "$HOSTED_OMEGA"`
from the proofs checkout. Each changed or omitted file, any restored
pipeline path and a dangling directory link must fail. These checks
establish source identity only.

### Admission from the hosted image

The independent preflight accepts the 190,137,185-byte Linux x86-64
publication from [cefd942](https://github.com/CathedralOS/Omega/tree/cefd9420bd2e89d5c2e359579d6aca8a52b07f1d).
It needs the reviewed checkout, the image, the receiver's lock and an
independently approved lock digest. It reads **no execution files**.
The same preflight is mandatory in the paired verification command.
The ordinary Rust binary does not invoke that command.

| Check | Result on this image |
| --- | --- |
| Executable bodies matched against their invocation records | 11,024 of 11,024 |
| Active bodies from entry 1 | 9,483 |
| Ordered synchronization rows | 581,203 |
| Candidate rows read directly from Psi | 416 |
| Published provider selections for Linux x86-64 | 11 of 68 |
| Distinct Linux boundaries with a selected candidate | 117 |
| Guest bindings recovered from those selections | 82 of 82 |
| Independently derived bindings matching both installations | 422 of 422 |
| Completion occurrences matched to the public exit | 68 of 68 |
| Rust ordinary launches | 2 of 2 working |
| Compilers qualified for this exact CLI profile | **1 of 2** (Rust) |

[CliCode](PsiCliCode.lean) starts the behavior table at byte 37,909,545
of this authenticated image. It reads the provider candidates, intervening
declarations, every block, operation, terminator and machine contract.
The last machine must end at byte 95,165,337. These reviewed offsets
are specific to this semantic identity and manifest. The checker rejects
a discrepancy with the independent invocation table. It has no generic
fallback for an unknown opcode. Only the hosted grammar adds the reviewed
predicate, packed arithmetic, CPU feature and local disposal forms.

[CliDispatch](PsiCliDispatch.lean) selects guest candidates using full
conformance paths, declaration names and package owners. Several target
conformances can share a machine. It rejects ambiguous choices, constructs
guest edges before computing reachability, then limits native grants to
live calls. The mandatory kernel checks closure independently. The
two exit records identify 105 as the public requirement and 164 as the
host primitive. The selected guest completion enters machine 185 at
the host completion. Dormant and repeated sites must agree too.

[CliSelection](PsiCliSelection.lean) reads all 68 fused provider
selections from byte 37,902,651 up to the behavior table. It requires
matching owner and custodian keys, checks the empty export and opaque
representation tables and verifies the ordered Linux service roster.
It joins each candidate's declaration and receiving application to the
same selected service, package and provider. Every candidate must have
a supplying selection on at least one target. Only the eleven selected
Linux x86-64 services can supply this installation.

The join gives 117 distinct Linux boundaries. Of these, 81 supply guest
calls and one supplies the guest completion. The other 35 have no slot
in this program's synchronization rows. Selection does not add slots or
make dormant code reachable. The checker removes guest resolutions from
the proposed table, preserves the ordered keys and non-guest decisions,
and reconstructs all 82 guest resolutions. It also checks absence in
the opposite direction so a selected guest cannot become a host call
or an absent binding. Every preflight ticket must pass this check.

[CliStreams](PsiCliStreams.lean) reads the descriptor and byte count for
writes to slots 334 and 347. It checks the argument order, both forwarding
bodies and every possible incoming call to those bodies. The scalar values
are 1 and 2. [CliDescriptors](PsiCliDescriptors.lean) models guest slots
separately from native descriptors and open file descriptions. Closing a
standard stream allows a file to reuse its number. An uncertain close
leaves a tombstone. Issue may take any free guest slot, and requires the
kernel to supply a fresh simultaneously owned OS descriptor. Different
descriptors can refer to the same open description. The lock result
excludes waiting for every descriptor and set of holders using the
operand recovered by [CliFlock](PsiCliFlock.lean).

[CliInputs](PsiCliInputs.lean) checks the original four structural provider
contracts against 46 inputs at the hosted revision. Ten files changed.
Four CLI files cover snapshot loading, inspection, execution and file reads.
The six Rust changes cover the sealed Run and confined libc paths also
reviewed by the launch inventory. Seven further files bind the Linux guest
descriptor table, lazy translation, validation, dispatch, cursor selector,
synchronization classifier and embedding execution. The complete ordered
set of 53 source stamps is checked together. The older fixture checkers
continue to require their original source sets. In a separate copy of
the launch checkout, changing the final byte of each input in turn
and omitting each input in turn produced 106 refusals before admission.
The 15-file launch inventory rejected each appended byte and omission
in a separate 30 checks. Eight files occur in both sets.

#### What follows from the proof

* [CliPreflight.issue](PsiCliPreflight.lean) checks the declarations,
  image, approved lock, entry, directory, control graph, provider plan
  and cursor. A ticket supplies an initial state. Every current and
  suspended return position admits a translation, and all accepted
  translations fetch the action at the same position in the image.
* [CliSelection.origin](PsiCliSelection.lean) identifies the selected
  Linux declaration and application for any guest binding. `unique`
  proves that two accepted tables with the same ordered keys and
  non-guest decisions must agree on every guest resolution.
* [CliRust.provider_at](PsiCliRust.lean) excludes absent providers at
  every reachable slot, including saved frames. The proof covers
  arbitrary validated lazy translations, sponsor pauses, resumptions,
  failed operations and external waits. It never uses a post-run VM
  dump as a premise.
* [CliInvocation.forced](PsiCliInvocation.lean) derives mandatory launch
  from the modeled invocation guard and execution. No certificate is
  passed into the run relation. For the independently generated plan,
  `enabled` and `equivalent` show that a run can start and that the
  reachable configurations coincide with the cursor semantics.
  `deadlock_free` excludes bad code, internal blocking and reentry
  under the explicit `Realizes` and host contracts. `realizes_iff`
  proves the executable receiver check equivalent to that installation
  premise. `received` applies the result to every modeled run.

### Why the receiver check is mandatory in the Rust model

[CliProduction.before](PsiCliProduction.lean) starts at the guest call
with the actual register values. Its inputs are the pinned control
flow, a reviewed entry, the independent validation of the published
installation and a path to that call. It proves that the receiver returns
this view, that `CliInvocation.receiver` holds, and that the serial guard
succeeded. There is no hypothesis that the view realizes the certificate.
[CliProduction.deadlock_free](PsiCliProduction.lean) carries this result
through all modeled steps with a fixed owner, including pauses and
resumption. It excludes bad code, internal blocking and reentry.
`enabled` constructs a starting state at every reviewed entry. It does
not predict that external resources will be available.

There are three different comparisons.

1. [Control flow](PsiCliMir.lean) reads the pinned Rust MIR terminators
   for the 26 reviewed functions. The
   [exporter](psi_cli_mir.py) checks invocation uses across the entire
   CLI binary and host MIR before recording selected statements and all
   terminators. Lean
   reconstructs 1,871 blocks and 3,206 edges, including cleanup, unwind,
   local continuation and calls within the slice. Nine roots cover the
   run command, both arms of the saved-file test, cases, the common
   call, contained execution, profiling, capture and streaming.
   [Dominance](PsiCliFlow.lean) checks closure under **every** edge
   outside each successful branch. Each cut also has a path to its
   destination when the checks succeed. The single guest call requires
   successful readmission, adapter binding and serial construction.
   Separate checks cover five owner/constructor branches and 18 product
   and installation branches, including the Runtime result of the saved
   loader. Optional provision and target comparisons are checked inside
   their respective present arms.
2. [Selection](PsiCliClosure.lean) reads the eleven service surfaces and
   reconstructs method demand from entry 1 with no providers installed.
   Calling one method demands the whole fused service. There are 67
   choices after the first round and 117 after the second. A third round
   confirms equality. Among 82 guest slots, 17 inactive slots belong to
   demanded services. The unbounded production iteration may return only
   at a fixed point. `fixed` and `unique` identify that result without
   assuming an iteration bound. The proof keeps the closed, selected,
   retained, read-back and supplied rosters distinct until the relevant
   success edges. Both reviewed callers set the provider proposal to
   `None`. A separately supplied embedding proposal is outside this profile.
3. [Installation](PsiCliSupplies.lean) reconstructs the effective slots
   from the checked choices, 19 descriptor methods, five synchronous
   methods, 58 numeric methods, sealed storage and public completion.
   It compares all 422 positions with the independent image plan.
   [Serial construction](PsiCliOrdinary.lean) projects the retained
   instance, its actual bindings and exits against the immutable request.
   The Rust pointer and semantic-byte comparisons protect the instance.
   The full envelope and receiver lock belong to the independent
   preflight. A successful Rust comparison alone cannot authenticate
   another envelope.

**Trust boundary.** This is a result for the exact admitted Linux x86-64
image with its approved services and the modeled ordinary Rust routes.
The projection from the release and Rust operations to these semantics
is trusted. In particular the review assumes complete call resolution
for this slice, faithful Rust result discriminants, immutable product
ownership and value transfer, the semantics of provider reach and
adapter binding, and faithful capture of the VM and its synchronization
operations. The Rust binary does not invoke Lean. The proof establishes
an equivalent check under these contracts. It does not prove that a
different binary, arbitrary loader or every Omega build implements them.

The [MIR input](PSISYNC-CLI-MIR.tsv) pins the complete selected function
texts by SHA-256 and its own bytes by BLAKE3. Fifteen additional Rust
source stamps are checked in Lean alongside the receiver and launch
inventories. Reproduce the export at the reviewed revision with rustc
1.100.1 and the pinned build dependencies. In the Omega checkout use

```sh
export RUSTFLAGS="-C target-cpu=x86-64-v3 --emit=mir"
mbx check --release -j 3 --locked --offline -p terminal-runtime -p omega --lib
mbx check --release -j 3 --locked --offline -p omega --bin omega
```

From the proof checkout pass the six emitted MIR files in order.
The first file is the binary target containing `fn main`. The planning
crate is `admitted-native-inputs-to-abstract-operations`.

```sh
python3 -B -m soundness.synchronization.psi_cli_mir \
  "$OMEGA_BIN_MIR" "$TERMINAL_RUNTIME_MIR" "$COMPILER_MIR" \
  "$PLANNING_MIR" "$PSI_PROVIDER_SELECTIONS_MIR" "$TERMINAL_INTERPRETER_MIR"
```

The source checks do not prove Build evaluation, the source-to-image
translation, binary provenance or faithful execution of Rust instructions.
The VM and host models still require faithful argument passing, adapter
implementation and the external descriptor contract. The stable-input
and digest assumptions above still apply. The result establishes no
termination, starvation or external I/O progress guarantee.

To run the preflight before launching a saved image, set `HOSTED_OMEGA`
to the tested checkout, `IMAGE` to the hosted publication and `LOCK`
and `PIN` to the independently reviewed receiver values. Run from
the proof repository with the pinned Lean toolchain and its C compiler.

```bash
python3 -B verify_soundness.py --psi-dispatch --cli-admission \
  "$HOSTED_OMEGA" "$IMAGE" "$LOCK" "$PIN"
```

The [negative controls](PsiCliPreflightCheck.lean) exercise 1,549 refusals.
The original 919 include missing capture, one edit to each binding and each candidate,
coordinated changes to the 68 declared and installed exit requirements,
five installation or code changes, a changed selector, an altered high
byte of the public exit requirement and four stream mutations. One
control rebuilds the graph and rows using a published Windows
provider (machine 148) at dormant slot 70. The generic serial guard
accepts this synthetic graph. Both Linux provider classification and
exact plan comparison reject it. The control does not establish that
a Rust loader can produce this graph.

The other 630 controls cover 110 selection changes, 351 application
or owner edits, 164 changed or missing guest resolutions, four raw
byte mutations and one substitution of a published Darwin console
(machine 23) for the Linux console (machine 9) at slot 1. The console
substitution preserves every non-guest decision and key. The check of
published selections rejects it independently of the full plan comparison.

The admission command also rejects 82 control-flow and source changes,
45 service and demand changes and 205 installation changes. This gives
1,881 negative controls in total, separate from the source review.
The command reports `receiver=verified scope=rust-cli-model`.
The paired check below additionally compares
the two actual retained installations and requires
`provider-selections=matched preflight=matched`.

### Reproduce the publication review

Use a separate checkout and Rust release binary from the publication
revision above. Keep the [test receiver](PSISYNC-CLI-PROVIDERS.md#prepare-an-independent-receiver)
isolated. Its Build uses the five authority and service imports from
`source/application/product.omg` together with that file's complete
`system_reach` and `dependency::add` call. Keep the receiver's own
application name and entry. Review its package decisions independently.
Set `LOCK` and `PIN` to that receiver's approved lock and BLAKE3 digest.
The four-probe lock belongs to a different SDK identity.

```bash
(
  cd "$PUBLICATION_OMEGA"
  export OMEGA_LIBRARY_ROOT="$PUBLICATION_OMEGA/source/library"
  "$RUST_OMEGA" build --emit-psi "$IMAGE" --target linux_x86_64 source/application/build.omg
)
python3 -B verify_soundness.py --psi-dispatch --cli-publication "$IMAGE" "$LOCK" "$PIN"
```

The comparison reports `syscall-adapters=35 native-names=39 ungranted=2
mapped-elf=2 rejected=138 installation=unverified`. The controls change
a callable, schema or supplier for each syscall slot and check all four
other records. The 20 mapped libc controls include duplicate or missing
rows, wrong suppliers, altered symbols, versions, objects and syscall
substitutions. They also exchange methods and change both copies of a
callable or schema in the decoded records. The 408 storage controls
change five declaration coordinates or operation choices and seven
modeled table entries for each Run. Another 237 controls cover all 39
method classes and three extra host slots. The 696 numeric controls
cover six declaration changes and six table changes per operation.
Another 78 changes test missing and superfluous method grants. The 18
lock checks cover ten mutations of the actual bytes and eight changes
to the model's active calls, bindings and candidate catalog.

For the saved installation, use the newer host binary referenced above.
Keep `IMAGE`, `LOCK`, `PIN` and the executable paths absolute. Use an empty
temporary directory for this one launch. `--max-psi-input-bytes` sets
the input budget to the actual file size. All semantic checks remain in
effect.

```bash
stage=$(mktemp -d)
cp "$IMAGE" "$stage/cli.psi"
mkdir "$stage/kept"
"$PATCHED_OMEGA" psi inspect --artifact "$IMAGE" > "$stage/inspection"
(
  cd "$stage"
  export TMPDIR="$stage/kept" OMEGA_LIBRARY_ROOT="$stage/absent-sdk"
  export OMEGA_HOST_PACKAGE_LOCK="$LOCK" OMEGA_HOST_PACKAGE_LOCK_BLAKE3="$PIN"
  "$PATCHED_OMEGA" run --keep --max-psi-input-bytes 185908683 --target linux_x86_64 cli.psi -- --help
)
python3 -B verify_soundness.py --psi-dispatch --cli-snapshot \
  "$IMAGE" "$LOCK" "$PIN" "$stage/inspection" "$stage"/kept/omega-run-*/
```

For the ordinary pair set `HOSTED_OMEGA` to a clean checkout of
`cefd9420bd2e89d5c2e359579d6aca8a52b07f1d` and use its release binary
as `PATCHED_OMEGA`. Keep the independently approved receiver from the
previous example. Run from the proof repository.

```bash
pair=$(mktemp -d)
mkdir "$pair/direct" "$pair/saved" "$pair/image"
(
  cd "$HOSTED_OMEGA"
  unset OMEGA_HOST_PACKAGE_LOCK OMEGA_HOST_PACKAGE_LOCK_BLAKE3
  export TMPDIR="$pair/direct" OMEGA_LIBRARY_ROOT="$HOSTED_OMEGA/source/library"
  "$PATCHED_OMEGA" run --keep --target linux_x86_64 source/application/build.omg -- --help
)
cp "$pair"/direct/omega-run-*/program.oterm "$pair/image/cli.psi"
python3 -B verify_soundness.py --psi-dispatch --cli-admission \
  "$HOSTED_OMEGA" "$pair/image/cli.psi" "$LOCK" "$PIN"
(
  cd "$pair/image"
  export TMPDIR="$pair/saved" OMEGA_LIBRARY_ROOT="$pair/absent-sdk"
  export OMEGA_HOST_PACKAGE_LOCK="$LOCK" OMEGA_HOST_PACKAGE_LOCK_BLAKE3="$PIN"
  "$PATCHED_OMEGA" run --keep --max-psi-input-bytes 190137185 --target linux_x86_64 cli.psi -- --help
)
"$PATCHED_OMEGA" psi inspect --artifact "$pair/image/cli.psi" > "$pair/inspection"
python3 -B verify_soundness.py --psi-dispatch --cli-snapshot \
  "$pair/image/cli.psi" "$LOCK" "$PIN" "$pair/inspection" \
  "$pair"/saved/omega-run-*/ "$pair"/direct/omega-run-*/ "$HOSTED_OMEGA"
```

The pair reports `execution=rust-cli-model`. An isolated saved snapshot
without its paired review still reports `execution=unverified`.

### Qualify the ordinary Rust workload

The workload path binds the producer as well as the receiver. Use the
reviewed Linux release (SHA-256
`5064697c77583cd4dded0f55937588db98216e2939cff78890632db7ea731123`),
the reviewed Omega checkout, and the absolute path to a separately
approved receiver lock. The release and image pins are deployment
assumptions. They cannot be supplied by a command-line override.

```bash
export OMEGA_LIBRARY_ROOT="$HOSTED_OMEGA/source/library"
export OMEGA_HOST_PACKAGE_LOCK="$LOCK"
export OMEGA_HOST_PACKAGE_LOCK_BLAKE3="$PIN"
python3 -B verify_soundness.py --psi-workload \
  "$HOSTED_OMEGA" "$PATCHED_OMEGA" source/application/main.omg
```

For an independent test of the release and caller checks, use the same
environment, the reviewed image and the MIR inputs above. This test
rejects a changed producer, a changed image, four invalid receiver
configurations and two additional call sites outside the selected
functions. It does not run the guest.

```bash
python3 -B -m soundness.synchronization.psi_cli_workload_test \
  "$HOSTED_OMEGA" "$PATCHED_OMEGA" "$IMAGE" \
  "$OMEGA_BIN_MIR" "$TERMINAL_RUNTIME_MIR" "$COMPILER_MIR" \
  "$PLANNING_MIR" "$PSI_PROVIDER_SELECTIONS_MIR" "$TERMINAL_INTERPRETER_MIR"
```

The workload checker removes receiver authority from the producer
environment.
It publishes a fresh image with `build --emit-psi`, checks the release
and image, and runs the trace-free Lean preflight **before** either
qualification launch. It requires a fresh direct compilation and a
separate authorized saved launch with no SDK. Both retained programs
must be byte-identical to the independent publication. The paired check
compares their actual installations as an additional regression test.
Neither observed transitions nor `--help` output prove the theorem.
On the reviewed build the final line is
`hosted-cli compiler=rust direct=checked saved=checked scope=rust-cli-model`.
The checker refuses a missing lock, symlinked lock, malformed or
mismatched approval, changed release or different image. The original
source-only edition cannot fall back to this path.

Local package identities [include the canonical path](https://github.com/CathedralOS/Omega/blob/cefd9420bd2e89d5c2e359579d6aca8a52b07f1d/source-rust/subsystems/package-manager/source-acquisition/identity/git.rs#L102-L106).
The reviewed publication used `/workspace/Omega/.agents/worktree/worker-1`.
The source revision is the head of [Omega #19059](https://github.com/CathedralOS/Omega/pull/19059)
(`refs/pull/19059/head`). Verify the full commit ID above when reproducing
it. The merge commit may include unrelated changes.
An identical source tree at a different location can produce different
code and bindings. In the relocation control 214 of the 215 distinct
package owners in the name table changed. The two fresh outputs agreed
at the new location, still 190,137,185 bytes long, but had SHA-256
`45e4f70daee2ddc35f2ef2795d1c848fc14fba304a7f86e8408b5f5a9e5e9fa3`.
Both the workload identity check and the Lean preflight independently
refused this variant. A new layout requires its own translation
validation. To check the already reviewed publication without rebuilding,
use `--cli-admission` with its exact bytes and the reviewed input tree.

## Reproduce

For the historical refusal control use the af836f5 source review
revision and a path to its compiler. Run the following from the proof
repository.

```sh
export OMEGA_LIBRARY_ROOT="$OMEGA/source/library"
python3 -B verify_soundness.py --synchronization
python3 -B verify_soundness.py --psi-source-measure "$OMEGA"
python3 -B verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" source/application/main.omg
```

The source survey reports declaration coverage separately from v6
certification. On the [earlier survey revision](https://github.com/CathedralOS/Omega/tree/7c294063900907e2149d6c1b5dc745dc8872cc38), v6 certified 0/1 applications,
0/392 program samples and 2/1,592 spec samples. None of those figures
give either production compiler credit for the CLI.

The explicit workload command **must exit nonzero** on this revision.
It checks the 46 provider source inputs, the service plan and storage
controls, both producers' source paths and the exact inventory before
refusing. The first nine names are the gap in the existing console
profile. They are covered in the new source catalog, but they still
need full executable evidence. The self-host checks include 24 dispatch
and wire edits, 32 request and row edits, 13 entry identity and schema edits,
70 command and verdict edits,
17 provider edits, 48 publication edits and 30 additional edits to
scope, evidence handling and restrictions. The Rust receiver check
exercises 54 changes. These commands do not run the hosted CLI.

## Host review

[PSISYNC-CLI-HOST.tsv](PSISYNC-CLI-HOST.tsv) joins each one-based row
of the unchanged [Construction manifest](PSISYNC-MANDATORY.sha256) to
one current path. The four tab-separated columns give the original
ordinal (or `+` for support), review group, SHA-256 and current path.
[The checker](psi_cli_host.py) pins both lists, requires complete
ordered coverage and rejects duplicate paths, aliased files, missing
inputs or digest drift. It reads library inputs from the selected SDK.
It repeats the file check after the controls. The 72 support rows include the shared scalar, service schema,
filesystem and value transfer definitions. They do not enter
the denominator of 210.

Against [the previous revision](https://github.com/CathedralOS/Omega/tree/9092c6baffdd484a5bb38321531f96a78cb51150)
there were 125 identical paths, 8 unchanged moves and 77 changed inputs.
The [publication revision](https://github.com/CathedralOS/Omega/tree/0c06361852289de8c48bc051a4701c37a369c587)
cleared those 77 plus changes to rows 23, 88 and 90. For the
[af836f5 source checkpoint](https://github.com/CathedralOS/Omega/tree/af836f55a5a9ef8d77d4cece0a377c2022d5284b)
we compared all 14 tracked changes, including support row 270, and
added 10 dependencies. Five of the new dependencies also differ between
these revisions. The new comparison is **122 unchanged, 7 identical
moves, 81 reviewed changes, 0 pending**. All 282 changed and 282 missing
input controls failed as required. The publication above carries no
execution credit to the newer source revision.
Review records the scope of the source comparison. It does not extend
the compiler theorem to those files.

| Review | Rows | What was checked |
| --- | --- | --- |
| Imports and layout | 152, 155, 157, 159, 160, 162, 171, 179, 186 | Compared the old and new bodies after import moves, comments and line wrapping. Every successor is pinned in full. |
| Entry identity | 193, 194, 201 | The original import rows now also check the selected identity span, two distinct schema arrivals and equal verifier entry. |
| Removed helpers | 14, 57, 88, 90, 122 | Removal of the integer reader, caller recorder, standalone candidate record helpers, `project_arc_for_machines` and unused backing query. No new dispatch in these deltas. |
| Runtime provisions | 24 | Removal of the component error constructor. Provider and identity controls check the remaining admission path. |
| Target restrictions | 21, 23 | Unsupported architecture returns false or no realization. Interrupt settlement requires a native engine, exact boundary and operation. No new backend is admitted. |
| Receiver and publication | 4, 11, 104, 110 | Checked-program purpose, policy, retained identity and receiver pin through Rust publication and reopen. |
| Serial execution | 38, 109, 116, 121 | Separate hardware, publication and runtime policies, sealed byte-run class, installed storage identity and exclusion of competing providers. |
| Storage | 133, 140, 141, 143 | [Prefix equivalence and local access](PsiCliStorage.lean), resident hints on transfer, [15 source changes](PsiCliStorageCheck.lean). |
| Self-host publication | 151, 153, 154, 156, 158, 184, 189, 195, 203, 205, 206, 208 | [Build preparation, verdict, invocation ownership, request index, checked publication and fetch](PsiSelfPublicationCheck.lean). The explicit Build branch still refuses after preparation. |
| Evidence inspection | 187, 188, 196 | Parameter boundaries, ambiguity, exhaustion, seal counts, section bounds and comparison with re-encoded goals. The goal encoder is reviewed below. |
| Lowering and interpreter storage | 202, 204, 210 | [Field paths, borrow permissions, stored view owner, identity, overlap and copy depth](PsiCliPlaces.lean), checked against 42 changes to the lowerer, storage code and engine. |
| Package declarations | 163, 168, 172, 178, 192, 207 | [Restricted package grammar](psi_cli_packages.py), 122 source dependencies and 43 test registrations. |
| Test fixtures | 165, 166, 170, 174, 182, 198, 209 | Pinned test bodies and their use as test groups in the reviewed Builds. No inference about the tested backend's correctness. |
| Byte and evidence publication | 183, 185, 191 | Checked byte extents, bounded list lengths and shared predicate fields. Access and multiplicity, mixed parameter order, target identity, crash ownership, integer goal formation and seal payload bounds. |
| Scalar inspection | 190, 197, 199 | Entry and original machine IDs, call targets and crash masks, selected graph, evidence owners and complete synchronization scan. |
| Structural operations | 200 | The shared scalar table fixes the unary and binary trap codes and operand counts. Case membership carries source, path and variant. Array construction carries ordered owned elements. The three lengths carry an access-qualified argument. Byte reads carry that argument, index, length and obligation. |
| Target selection | 12, 18, 164 | Exact Psi staging, separate Alpha product, screening before supplier binding, propagation of admission failures, native authorization before the stack/register split and allocator and emitter verdicts. |
| Native bridge | 167, 169, 173, 176 | Selected profile and entry, register and stack argument limits, operation ID and widths, rejection of unknown returns, scratch and liveness limits. |
| Wasm output | 175, 177, 180, 181 | Return space, memory32 address and alignment limits, memory/table/global type constraints, local and operation pools, section scan and original fingerprint. |

### Output review and proof boundary

[The source controls](PsiCliOutputCheck.lean) check 18 changed files
and 13 cross-references. The references include the Rust readers of the
carrier and operation seals, the self-hosted goal comparison and global
synchronization scan, and the wire declarations. The workload driver
checks the exact ordered list of file paths and 251 control results
against the pinned inventory. A missing review, different ordinal, or
partial count fails the check. String and declaration comparisons are
drift checks under the stable-checkout assumption. They do not prove
that either implementation parses arbitrary input correctly.

[The hosted model](PsiCliOutput.lean) proves the following properties.

* The restricted borrowed-view decoder accepts exactly the shape tag 4,
  carrier tag 1 and shared or mutable access byte 2 or 3, leaving the
  following bytes intact. No capacity word belongs to this carrier.
* An accepted obligation table has one zero for every retained operation
  in its original block. An ordinary read implies the historical strict
  check. A trapping integer in a successful read requires native mode,
  an explicit Trap route, a false empty-frame flag and a primitive from
  1 through 7. An absent frame does not establish an empty frame.
  Tags 66, 107, 112, 115, 147 and 151 are excluded, as are local record
  operations outside the scalar vocabulary.
* Both readers check the unfiltered synchronization rows, including
  unselected bodies. Neither the complete nor the retained rows can
  witness a blocked group. Only the strict branch proceeds to the
  existing output selector. Its selected rows inherit the same result.
* The Wasm writer's two capacity checks leave room for all five slots
  of the longest return sequence at every permitted index.

The model assumes faithful decoding of the same immutable artifact,
including all effects, obligation IDs, crash masks and links. A stored
fingerprint alone cannot justify an integer proof. The publisher binds
the module, machine, obligation and encoded payload. The Rust reader
checks the site, goal and seal integrity. The self-host reader compares
re-encoded integer goals, rejects seals on the unselected route and
keeps them outside the selected closure. The reviewed scalar profile
does not consume nonzero integer obligations. Neither native nor Wasm
execution coverage expands.

For a successful disjoint copy in the field model, different source
keys have different destination keys. The copied cell keeps its type
and opaque identity. Removing rows under the destination keeps every
source row and all siblings. The model assumes well-formed roots and
segments. It does not prove the entire heap representation or rollback
after a partially failed write. The source check requires the engine
to return malformed event 89 on a failed store. This supplies no
authorization to resume a failed operation.

A source artifact may still need providers. [Reopening](PsiReopen.lean)
does not install them. The [request index](PsiRequestIndex.lean) checks
which obligations correspond to boundary calls. It grants no permission
to handle a request.

The legacy source-only workload check still refuses publication. The
hosted edition separately checks the release, both complete installations,
code, dispatch, the blocking graph and invocation semantics against the
same publication. The [execution family inventory](PSISYNC-MANDATORY.md)
tracks input checks separately from the language-wide compiler theorem.
