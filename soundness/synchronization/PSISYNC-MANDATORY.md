# Mandatory synchronization admission

A program could previously run after its installation failed serial
admission. The ordinary Rust host now refuses the launch. The historical
strict names refer to the same functions. A report, an earlier invocation,
producer trust or a selected test cannot authorize another launch.

## What is enforced

| Execution family | Admission boundary | Remaining obligation |
| --- | --- | --- |
| v6 source executable | Existing checked compiler and loader | Restricted grammar and host contracts |
| Rust interpreter | Check the whole module on publication and raw entry. Hosted launches check the exact installation before the first quantum. The VM validates each translation and checks the active machine, block and instruction before use. | Rust correspondence, external adapter contracts and source extraction |
| Rust native including Wasm output | Check the retained root and components before lowering and reuse. Check compiler builtins during provider admission. | Final code, linking, foreign providers, deployment and hardware |
| Self-host Psi | The publisher reopens the emitted image. Ordinary local execution checks for zero obligations and screens each fetch. Request-bearing embeddings need separate authorization. | Complete payload decoding, frame and handler correspondence |
| Self-host native | The shared scalar decoder checks the whole image for the direct, canonical and full native drivers before native instruction selection or container emission. | Scalar decoding, translation, ABI and deployment |
| Self-host Wasm | The freestanding, core module and component producers all use the same scalar admission check. | Production byte validation, general lowering and host correspondence |

All six families have an input admission rule. Only the restricted source
family has the complete v6 compiler theorem. An input check alone cannot
certify emitted machine code or guarantee that a supplier is available.

The scalar decoder constructs an executable input only after checking
the complete catalog of the same artifact. An incomplete scan, obligation
in any body or supplier slot returns an unsupported shape. A missing root
returns its own refusal with the fingerprint and no executable program.
The direct, canonical and full native drivers consume this shared result.
The raw five-stage helpers are private to their packages. Compiler data
structures passed to lower-level stages remain trusted.

The hosted default application build calls the canonical driver and checks
the selected target, entry and program fingerprint before publishing.
General hosted builds remain incomplete. The direct driver permits up to
64 blocks per machine and 32 machines. The canonical and full pipelines
each share 16 blocks across at most eight machines.

The Wasm producers are compiler library APIs. The general core module
producer accepts additional operations, parameters, branches and calls.
The component producer first compiles that same core module. Both have
the modeled decoder admission implication. Only the closed freestanding
profile has the narrower instruction-kind theorem.

For Wasm32 freestanding the driver additionally requires exactly one
parameterless machine and one block. Stack-shaped unsigned 64-bit
constants and wrapping addition, subtraction and multiplication may
produce the result. A unit return uses an empty stack. The only export
is <code>_start</code>. A nonzero process result traps. There are no
imports, memories, tables, indirect calls or shared state. The driver
stages the entire module and publishes only when it fits.

The source runner matches the published fingerprint and bound entry.
The target-aware saved runner resolves the unique checked entry for the
requested target from the decoded contracts. Both the synchronization
scan and the initial frame use that entry. The package's instruction
tests build synthetic frames internally. Their ability to index individual
operations does not authorize those operations at the public entry.
Boundary calls and atomic operations still create nonzero obligations.

## Proof and implementation boundary

[PsiMandatory](PsiMandatory.lean) proves that the whole-module screen
rejects any unsupported typed row, including dormant bodies, and any
missing, reentrant or interrupt boundary used by a call or exit.
The v6.4 screen allows a checked caller-owned transfer at a call only.
Native-only hardware rows may pass the separate publication rule.
They cannot pass the interpreter screen.
The self-host rule requires a complete nonempty projection without slots
or obligations. Its conclusion excludes a blocked group in that projection.
The screen depends on faithful extraction of rows and declarations.

[PsiSavedOutput](PsiSavedOutput.lean) proves that any driver composed
with the modeled decoder can succeed only after the shared rule accepts
the exact input passed to that driver. If there is no entry, no driver
receives a program. A nonzero row in any body prevents
selection. The modeled native and Wasm selection rules also check every
operation in every entry block, including unreachable blocks. The Wasm
theorem restricts the projected instruction kinds. Helpers are represented
by their synchronization rows. Faithful decoding, actual instruction
selection, call linking and binary encoding remain trust boundaries.

[PsiPortableBatch](PsiPortableBatch.lean) models standalone Psi
publication across multiple target requests. A successful batch implies
every requested target checked the same complete bytes and manifest,
fit both the workspace and the inclusive quota, and resolved its contract to the checked
entry. A later agreement cannot erase an earlier disagreement. Even
identical fingerprints and manifests cannot authorize different bytes.
The proof assumes one fixed catalog decoder and target lookup and
does not cover filesystem publication.

[PsiWasmBytes](PsiWasmBytes.lean) checks a closed freestanding module
against a typed scalar block and the admitted instruction sequence. It
checks the complete envelope, canonical lengths, constants, operands,
result and exit sequence. For every accepted input, each reachable
state of the byte interpreter corresponds to the scalar machine and
cannot be stuck. A nonzero return intentionally traps. This theorem is
conditional on validation. The ordinary writer does not invoke Lean.
The source projection, SSA well-formedness and correspondence of this
byte interpreter to an external Wasm engine remain obligations.

For the hosted model, a successful launch implies a nonempty executable,
a captured installation and successful replay. The theorem establishes
exact bytes, entry, descriptors and linked bodies. Replays of that same
installation agree on the provider for every slot. Every modeled execution
excludes internal deadlock and reentry under the existing environment
contract. No observed trace enters the theorem. External waiting,
termination, fairness and the behavior of arbitrary foreign code remain
outside this result.

[PsiCertified](PsiCertified.lean) packages the result of mandatory launch
with its proof. Erasing the proof must recover the same decision, including
refusals. The image-backed replay path consumes this result. Report-only
comparisons still use the diagnostic replay path.

The step relation reads the installed bodies and keeps one certificate
through calls, transfers, returns, rows, pauses, resumes and polling.
Induction over runs gives the hosted execution relation and preserves
the identity and provider conclusions above for a fixed installation.

### Ordinary Psi control and indexed execution

Two calls can have the same neutral synchronization tag and different
destinations. The hosted checker also needs the actual instruction at the
current machine, block and position. [PsiCursor](PsiCursor.lean) checks
every block, including dormant ones. Each operation has a continuation,
each block has a terminator and every successor is present. Calls push
the next PC. A normal return pops that PC or stops at the root. Both
conditional arms and every structural case are possible. The proof
permits recursion, loops, sponsor pauses and external waits without a
step bound. It treats invalid data and crashes as explicit failures.

[PsiVm](PsiVm.lean) resolves each indexed callee and both coordinates of
every fast edge against the immutable source roster. A generic site reads
the original instruction at that position. The checker requires equal
lengths and compares every site in order. `run_iff` covers lazy selection
of any accepted translation at each step. `manifest_iff` proves that a
single checked translation of all machines has exactly the same
reachable states as the cursor. A missing machine cannot make the
theorem hold by eliminating its runs. `manifest_available` establishes
a usable instruction for every ready PC.

[PsiControl](PsiControl.lean) rebuilds the ordered calls, raw slots,
synchronization rows and trailing may-block declaration of each body.
It requires exact agreement with the source of the mandatory
certificate. A provider call or transfer uses the target found for that
particular slot. `provider_exact` proves the lookup. A scheduler cannot
select another member of the same body. The checker refuses instructions
it cannot represent, including indirect calls, suspension crossings,
assembly exits and cleanup that invokes a machine. A crash route bucket
holds predicates only. `call_outcome` covers a sponsored call entering
its target or stopping with an error that stays stopped on resume.

The image-backed checker uses `issue` to bind the mandatory certificate
to the ordered inventory and the static translation. For each issued
certificate and every contracted environment, `all_runs` gives the
mandatory launch decision, an initial state and equivalent reachable
states in both models. For every reachable state
`replay_safe` preserves the bytes, entry, linked inventory and absence
of internal deadlock, reentry and invalid instruction fetch.
`Cursor.progress` allows explicit errors, external waiting and budget
pauses. It makes no termination or fairness claim.

An unbound call is an explicit instruction. `unbound_iff` requires
the precise slot to have a valid fact 253 and target zero. A missing
record, an unbound exit or a deferred component cannot use this rule.
The checker retains the call position and requires its continuation.
Only the generic VM instruction can represent it. The mandatory
certificate checks all machine bodies and rejects this fact in a
callable body. `unbound_unreachable` combines that exclusion with the
call stack invariant to prove that neither the current PC nor any
return PC can point to the unbound instruction. `lazy_bound` and
`manifest_bound` transport the exclusion through the VM fetch.
The defensive error for forcing such an instruction is unreachable.

The two launches must use the same published bytes, source control
and indexed translation. Each launch must pass mandatory admission
independently. For matching installations, `paired_runs` proves that
the control decision transfers, every provider lookup agrees and
both VMs reach exactly the same states in the same environment. This
allows separate live-set witnesses. `changed_slot_refused` rules out
a match if even one lookup differs, including a change to a different
valid provider. The checker still checks both launches. The comparison
covers the modeled provider facts and destinations. The host must
implement those facts faithfully.

The production VM validates a machine before caching it. A mismatch
is a cached error. Validation reads callee IDs without recursively
initializing another machine. A direct or saved `run --keep` writes
`psi.vm` by translating the same admitted image one machine at a time.
This static reconstruction includes dormant bodies and is independent
of which instructions ran. It does not capture the in-memory cache.
`psi inspect` projects canonical control from the closed image.
Neither text file grants execution authority. Rust enforces local
control validation in ordinary runs without loading a Lean process.

For retained hosted installations, Lean [reads synchronization control
from the machine bodies](#synchronization-control-in-machine-bodies)
and requires the Rust projection to match. Lean also checks the
[selector used on each Rust fetch](#rust-instruction-selection-and-saved-returns).
The model still assumes that
the live Rust decoder and generic dispatch implement these actions,
including the classification of local work and cleanup, and update the
PC and stack faithfully. Host contracts, operand values, memory safety
and target-specific layout decisions remain outside this proof. The
stronger control check qualifies a subset of hosted launches. Other
executions retain their existing admission rule.

[PsiRebind](PsiRebind.lean) extends the model to repeated admission
during an outstanding external wait. Only a previously unbound dormant
slot (fact 253) may acquire a provider. The image, entry, raw bodies,
offers, descriptors and environment stay fixed. A deferred component
(fact 250) still fails. The proof transports the entire execution to
the newly admitted installation, including the suspended stack, and
preserves safety through any number of such changes. This does not
authorize replacing an active provider or changing bindings on an
ordinary sponsor pause. Correspondence with Rust recapture and the
external adapter contract remain trusted.

The Rust raw runner owns a private frame. Each production dispatch takes
a single-use borrow of the frame, handler and component table. The
self-host runner nests its loop inside the admission check shared by
source and saved execution. Both implementations retain separate
synthetic instruction tests.

### Process exit requirements

The public exit and the primitive that completes it may use different
boundary IDs. Both can end in the same modeled effect. Comparing the
effect alone loses which public operation the host promised to handle.
For example, `exits=1:1,2:1` records that site 1 and primitive 2 both
require public boundary 1. Changing just the last field to 2 keeps the
same provider, instruction count and effect rows.

[PsiExitLinks](PsiExitLinks.lean) checks the ordered pairs of actual and
public IDs at publication and installation. The list includes every
occurrence, even repeated sites in dormant bodies. Image replay requires
one pair per exit slot. Control replay also derives the list of actual
IDs from the raw blocks. A checked transfer must use its own requirement
and a nonzero provider. A host completion must have fact 5 and no machine
target. Its public requirement need not have a separate instruction.
Older diagnostics without links can only enter the report comparison.

`site` gives the unique public requirement and route for each exit.
`changed_host` rules out a substituted requirement with the same host
effect and fixed publication. `all_runs` combines these checks with the
mandatory launch, an initial configuration, cursor equivalence and the
existing safety result for every modeled run.
Given two independent mandatory admissions for one publication and
identical installed bodies, `paired_ids` proves that after the first
link check passes the second succeeds exactly when it preserves the
ordered requirement list. At each position both launches resolve the
same provider and action. This result applies before assuming success
of the second link check.

Rust derives the requirement separately from the installed program and
the closed artifact. Both declarations must be process exits, and the
public requirement must resolve to itself. The host checks a grant
against the semantic program identity, the live simulated process domain
and the complete demand at readiness, resume and completion. Direct and
saved runs each need their own local grant. The text evidence cannot
create one. The ordinary interpreter does these checks in process.
It does not run the independent Lean verifier.

### Reading boundary declarations from the executable

Two matching reports can agree on a false public requirement or omit
every exit. A failed decode used to look like an empty table when
neither report named an exit. Every image-backed control replay now
requires positive evidence from the executable. Projection and
installation reports alone cannot establish a control result.

| Control result | Required evidence |
| --- | --- |
| `boundary-table=empty` | The proof scope names no boundary. The selected entry matches. The physical boundary count is zero, followed by an empty calling signature table. All typed bodies, including dormant ones, have no boundary sites. Offers, bindings and exit lists are empty. |
| `exit-bytes=checked` without a service Build | The proof scope names exactly the two process exits in declaration order. All boundary sites are exits. The selected entry, physical public requirement, ordered links and installed provider pass the checks below. |
| `service-build=checked exit-bytes=checked` | The named Build selects the entry, project key and service set. The image and installation agree on either the same two exits or the complete reviewed Linux console profile, including the two exits and all other slots. |

An empty boundary table says nothing about other effects. The independent
whole-module screen, mandatory installation and VM checks still apply.
Without a matching service Build, ordinary boundary calls fail this extra
control check even if an installation by itself would be legal.

[PsiExitBytes](PsiExitBytes.lean) starts at byte zero of a PSIART v4
artifact. It checks the envelope lengths, confines the semantic cursor
to PSITERM 325 with vocabulary 143, and walks the name, proof,
structural and service tables in order. No argument supplies the
declaration offset. `agreement` proves the boundary IDs read from the
proof scope agree with the table in the same traversal. Clearing the count
cannot erase surviving references. The nonempty profile has two checked
declarations, a public provider and a sealed primitive, each taking one signed
32-bit argument. It requires both completion tags and the primitive's
reference to that very public ID. Unsupported shapes fail control
qualification. A decoded pair cannot be hidden by stripping the sites
from the projection.

[PsiExitOrigin](PsiExitOrigin.lean) binds the selected entry, the full
eight-byte little-endian requirement, the ordered control sites and
the installed provider to that reading. Both IDs must occur. Site
order and repetitions come from the code. `unique` proves that for a
fixed request and typed control, even changing both reports and the
bindings cannot produce a different accepted list of requirements.
`transfer` proves that a running public exit enters the chosen provider
and the next instruction finishes in the model when both steps have
budget and neither fails. `all_runs` preserves the initial state,
cursor equivalence and safety of every admitted execution, including
pauses and errors. The theorem does not require an execution trace.

`coverage` characterizes the two possible results of `covers`.
`unsupported` excludes a failed read, and `nonempty` requires both
sites and an actual installation link on a decoded exit image.
`covered_runs` carries this distinction through launch and every reachable
VM state on the installed bytes and entry. The typed graph comparison in
[the model examples](PsiControlExamples.lean) checks provider substitution,
branch order and dormant slots without issuing a control receipt.

The exit reader checks a prefix. A separate control check continues
through the machine bodies. Canonical artifact validity, offer extraction
in later tables and agreement with the Rust decoder remain trusted.
The exit check does not establish the truth of proof metadata, a
program's exit status, the semantics of the actual adapter or operating system
behavior. The live program and domain check is still trusted. The
source manifest pins the relevant decoder and runtime files for
review. It does not verify them.

### From a service Build to a checked installation

A short machine name can appear in multiple places. Matching the published
label alone missed a changed semantic declaration. A service check now
compares all of the following before giving the installed graph credit.

1. [PsiServiceBuild](PsiServiceBuild.lean) consumes the whole restricted
   ASCII Build. `extract_exact` recovers its complete token stream.
   `services_exact` requires unique targets including Linux x86-64 and
   one of three exact service sets. Each includes ProcessExit. A Build
   can add StandardOutput alone or both StandardOutput and StandardInput.
   Each service occurs once. Service admission requires `main.omg::entry_start`.
   The host reads a regular `build.omg` and supplies its canonical parent.
   Lean derives the expected key from that directory and the parsed product.
2. [PsiEntryNames](PsiEntryNames.lean) reads the semantic entry and the
   publication directory independently of the reports. It checks the
   section extents, canonical record lengths, consecutive IDs and source
   location records. The selected machine must have the Build entry name.
3. [PsiServiceWire](PsiServiceWire.lean) reads the declaration associations,
   candidates, machine blocking flags, service graph, roots and complete
   ordered boundary table. It retains the first machine’s package key from
   the declaration header after checking the repeated entry identities.
   It checks provider package keys, semantic names,
   callables, states and contract commitments. Each boundary's encoded
   declaration must match its earlier proof-scope copy byte for byte.
   The reader covers the reviewed scalar qualification, structural and
   console predicate shapes. It rejects an unknown shape.
4. [PsiSiteWire](PsiSiteWire.lean) reads the executable provider
   selections and candidates from the same bytes. Each fused selection
   must name the expected target, trait, implementation, package and
   custodian. Each candidate must bind the correct source and receiving
   applications, signatures, source package, machine and service ceiling.
   Without a Build the reconciled boundary declarations select either
   the empty roster or the exit-only roster. The body reader checks
   the roster before it can accept a single machine.
5. [PsiServiceAdmission](PsiServiceAdmission.lean) compares the machine
   directory, all flags, every offered target and each installed binding
   with those inputs. The exit-only case must still pass `ExitOrigin.covers`.
   For the console, slots 1 through 7 call guest providers, 8 forwards to
   the exit provider, 9 is the sealed primitive, 10 and 11 are descriptor
   operations and 12 and 13 must be unbound. The independent installation
   check rejects an unbound site in the active closure. The exit provider
   must start with the sealed exit action.

#### What the project key identifies

CLI MVP and Construction have the same entry name and the same service
set. Previously the checker accepted the CLI MVP Build against a retained
Construction publication and both of its installations. Comparing the
copies of the entry key inside the executable could only show that those
copies agreed. The new check requires the independently computed key at
publication and again on each installation.

For a named external local project, [PsiSourceDigest](PsiSourceDigest.lean)
computes 32 bytes of unkeyed BLAKE3. The local context hashes two fields,
`omega-external-source-context-v1` and `omega-local-project-v1`, with
little-endian 64-bit byte lengths. The package input has five fields with
big-endian 64-bit byte lengths. In order they are
`omega-package-key-identity-v1`, the product name, `external-local`,
the raw context digest and the canonical absolute UTF-8 directory.
This profile rejects unsupported roots. It never reads a project directory
or an expected digest from a producer report.

`owner_exact` gives the decoded key's size and equality. `same_owner`
shows that two successful translations of one request under the same
service profile have equal computed keys. `mismatch` rules out every
installation for a different key regardless of offers, bindings, control
and liveness. These statements use equality of the computed bytes.
They require no assumption that the digest is injective. The host supplies
the canonical path and stable files. The mandatory suite checks digest
vectors, the framing and real Rust publications. Agreement with the Rust
implementation for all inputs remains unproved.

The key can survive a source edit in place. Keep all source comparisons
and exact checks of the publication, installed image and VM. Moving a
Build to a different directory usually changes the key. To establish a
new Build correspondence there, republish and check both installations.
This extra comparison leaves the ordinary saved-image loader unchanged.

#### Service grants

The output-only Build has the same eight candidates and 13 boundary
declarations as the interactive console. Its roots are ProcessExit and
StandardOutput. The declaration graph still contains StandardInput as
service 6, outside those roots. Input slots 3, 4, 6, 10 and 12 must be
unbound. The installation check uses the same validated live set as the
mandatory certificate and excludes input provider machines 4, 5 and 7.
`no_input` proves that no current or saved frame in a reachable VM state
can enter those machines or fetch any typed input slot. It uses the
reviewed slot semantics. The machine body check grounds the typed
slots in the publication. The live interpreter must honor those slots.
A different host implementation of a declared output method still needs
its own contract.

Only this output profile reads shared references to earlier, plain
literal arrays of u64. The element identity, array identity, extent,
reference identity and shared access must agree. For two-domain scalar
catalogs it accepts exactly Saturating u8 with Wrapping u8 or Trapping
u64 with Wrapping i32, in those orders. Each requires two singleton
sets and matching coercions for every vacuous completion. This checks
metadata framing and local references. Rust still checks assignment of
the domains to body values. Declaring a numeric domain gives no
permission to emit a trapping instruction.

`candidates` compares the proof-scope declaration pairs and flags with the
supplied offers and control. `roster` also requires the executable provider
records. Shifting each executable boundary ID by the number of local
machines recovers the declaration ID. Order, duplicates and unused
entries matter. The substitution tests in
[PsiSiteWireCheck](PsiSiteWireCheck.lean) keep the declarations fixed and
change one or more fields of the executable roster. The mandatory test
also redirects the exit provider to another local machine in every copy
of a console image. Both preflight and installation must refuse it.

The ordinary exit-only SDK publishes Linux x86-64 first and the remaining
reviewed Build targets in binding order. Each inactive row must have the
same exit identity and custody. The checker requires distinct known targets.
The console adapter publishes only the two reviewed Linux selections.
A Build-free exit image must have just the single Linux selection.
`provider_pairs` shows that target metadata adds no executable offers.
`bad_roster` rules out installation for a Build mismatch even when
the active provider still matches. The mandatory test exchanges the
inactive Linux and macOS ARM64 rows of Dijkstra and requires refusal.

`site` starts at any
typed slot, including one in a dormant block. It establishes a declared
ID, the correct completion bit and the reviewed action. `unique` fixes the
binding even if both dispatch reports change together. `all_runs` retains
the mandatory launch, reachable initial state, VM and cursor reachability
equivalence, installed bytes and entry, and exclusion of bad code, internal
blocking and reentry for every reachable modeled state.

`--psi-workload` checks the service selection automatically on a matching
Build. Preflight uses the publication before either run. Each installation
must pass independently. Removing the Build cannot downgrade a console
image to an exit-only receipt. The Build classification survey does no
execution and issues no receipts.

These checks cover a Build selection and a hosted control graph. The
checker does not verify arbitrary Build execution or derive the Product
bodies from source. It relies on canonical validity of the remaining
semantic tables and operation seals, faithful Rust decoding and execution,
local provider authority and the behavior of external I/O.
The receiver authenticates its own package lock. A provider name or digest
does not grant permission. A successful ordinary compilation still does
not imply that the independent verifier ran.

### From file-local calls to the hosted VM

A call to `|a|::worker()` and a call to `|b|::worker()` can have the same
synchronization rows. The workload verifier now checks which declaration
each call names. It checks the publication before starting either launch,
then requires both installed machines to agree with that same source graph.
The existing whole-image, binding and VM checks remain mandatory.

[PsiCallSource](PsiCallSource.lean) reads a restricted ASCII grammar from
the source bytes. It accepts local file imports followed by parameterless
unit machines whose bodies consist of direct calls. It consumes the entire
file. For every accepted file, rendering the imports, declarations and
calls must reproduce the token stream. Comments end at LF or EOF. Raw CR,
attributes, data, parameters, other operations and external package roots
are outside this reader.

[PsiCallPackage](PsiCallPackage.lean) checks the Build tokens. A supported
Build imports `main.omg` as `app`, sets an application name and binds
`|app|::main` for Linux x86-64 alone or for the exact seven-target list
in the standalone sample. The Product reader uses the root package's
`.omg` files, excluding the root Build. Every import needs its exact
package-relative file, even when unused. Each file has its own aliases.
The checker rejects duplicate aliases and duplicate declarations in one
file. The same name in different files denotes different machines.

The entry is machine 1. Numbering uses `main.omg` first, then remaining
file paths in lexical order and declaration order within each file. A
different numbering, inlining or elimination can cause a safe program to
fail this check. `complete` relates every supplied file to its tokens and
each declaration to every ordered target in the graph, including repeated
calls. Each machine consists of block 1, the direct calls and a unit return.

[PsiCallIsolation](PsiCallIsolation.lean) proves why runtime machines may
remain in the image. The source graph must be closed under calls. Publication comparison rejects a blocking
declaration anywhere in the image. The graph's installed machines must match at every position. By induction, every
reachable current PC and saved return PC stays inside this graph. Fetch
and the next step agree for every choice. The proof permits recursion,
pauses and explicit errors. The entire installed roster still needs
admission, including machines outside the graph.

[PsiCallAdmission](PsiCallAdmission.lean) combines this check with the
image-backed certificate. For any ticket and contracted environment,
`all_runs` establishes a mandatory launch of the same bytes at the selected
entry, an initial state, and equality of reachable configurations between
the installed VM model and the source call graph under the same scheduler
contract. Internal deadlock, reentry and invalid fetch are excluded for
all those states. The publication comparison on its own issues no ticket.

The independent workload verifier runs this translation validator.
It does not run inside every compiler invocation. It assumes stable host
file capture, agreement of the restricted source and Build syntax with
Omega, agreement of the live decoder with Lean and the existing hosted
contracts. The host compares source bytes around each qualifying run.
It cannot rule out a concurrent change followed by restoration. This
result gives no additional credit to the v6 atomic source inventory or
to native execution.

### Local transitions and optimized loops

An optimizer can turn a tail call into a jump, inline several local
machines and keep a separate copy of each original body. Counting calls
would reject that transformation. An empty effect report alone would also
accept a reversed branch or a lost call to an arithmetic helper. The
local-loop checker follows the source control through the actual blocks.

[PsiLoopSource](PsiLoopSource.lean) uses the existing local Build rule.
The only product file must be `main.omg`. It imports the numeric policy
and declares a unit main with sibling local machines. Parameters are
Wrapping u64 values. The grammar admits direct transfers, comparisons,
two-test short circuiting, selected arithmetic and bitwise expressions,
and an empty body. The full source must tokenize to the rendering of a
well-formed program. Targets must resolve uniquely with the right arity,
including in unused declarations. There is no generic expression or
indirect-call case.

[PsiLoopControl](PsiLoopControl.lean) pairs an instruction position with
the source operations still to execute. The finite search starts from
every declared state. The verifier checks the roots and every successor
independently of how that relation was found. In particular, it checks

- the true and false successors in order, including the skipped second
  comparison on a short circuit,
- a tail call and its saved unit return, or a finite expansion of the
  target's source body at the current instruction,
- the unique named operator for each scalar call, a local computation
  ending in a scalar return and the correct caller continuation, and
- a finite path past local operations and unconditional jumps. Replacing a
  required event with an endless jump fails the check.

If the finite search misses a successor, qualification fails. The
induction in `invariant` has no bound on execution steps or loop trips.

[PsiExitBytes](PsiExitBytes.lean) reads the single Wrapping u64 domain
from the same image as the structural carrier, proof scope and empty
boundary and calling tables. It checks the platform services with no
granted roots. The local-loop check matches the scope's machine count
to the publication directory and control. The entry and every state
name must agree at the same ID. A decode failure cannot establish absence.

[PsiNeutralExecution](PsiNeutralExecution.lean) screens every control site,
including dormant blocks. It excludes declarations that may block, slots
and access operations. [PsiLoopAdmission](PsiLoopAdmission.lean) combines
these facts with the installed VM checks. For every permitted execution,
`all_runs` relates each active and saved instruction to a source operation
or an allowed intermediate step. The indexed VM and canonical fetch agree.
The only reachable modes are running and paused. `paired` gives the same
reachable configurations and source relation after two independently
admitted, matching installations.

This is a synchronization and control result. It retains operator order
and both branch outcomes but forgets data values. It proves neither
arithmetic equivalence nor termination. The verifier pins the package
map and both numeric modules in the selected library before publication
and checks those files again before and after installation. It uses the
[reviewed support inventory](examples/construction-host/support.sha256).
Correct library resolution, stable files between checks, agreement of
the interpreter with the byte-derived control and the existing host
contracts remain assumptions. The ordinary compiler does not invoke this
additional Lean check. No new execution family receives the v6 theorem.

### Mandatory local source publication

The self-host Stage 07 publisher checks the prefix it just wrote. A
failed encoder, zero or oversized length, unreadable module, unexpected
entry or machine count, or a different identity causes refusal. The
decoder must find a published v4 image with a bounded, nonempty semantic
section. It compares the vocabulary, all 32 fingerprint bytes, the service
and boundary machine counts, and nine other declaration counts. The last
nine counts must all be zero.

[PsiReopen](PsiReopen.lean) follows both outcomes of `reopen_publication`.

* An image with services or boundary requirements is received with a
  load account and `prep_ok = false`. The `pending` theorem binds the
  exact prefix, identity and declarations. Both outcomes of a preparation
  charge leave it unprepared. Successful publication can therefore
  describe a program that still needs providers.
* The ready case requires both counts to be zero and a successful scan
  of the whole catalog. The `executable_iff` theorem gives exactly the
  original [strict local contract](PsiSelfPublication.lean) on that
  prefix. The zero-count wrapper cannot admit a received result.
  `no_blocked_group` transfers the existing theorem on its rows.

The local contract requires a complete, nonempty, slot-free scan within
the checked counter bound. A nonzero observation anywhere, even in a
dormant machine, precludes local admission. The interpreter repeats the
count check on its input. The `interpreted` theorem fixes the recognized
order and outcomes of the reopening branches. This is a restricted
source model. It assumes faithful decoding and correspondence of the
surrounding implementation. It does not infer byte equality from equal
digests.

The `shared` theorem covers a typed Rust input whose ordered tags equal
the accepted self-host rows. Every input then has the neutral constructor.
The Rust publication and invocation rules accept it, and all reachable
serial states exclude internal blocking and reentry. This does require
the equality of the two projections. Establishing that equality for
arbitrary compiler outputs remains open.

For an indexable entry, `launch` supplies an initial reachable state.
`all_dispatches` ties the actual tag and local callee to the published
semantic slice. `saved_frames` ties the block header and remaining count
to that same slice even when restoring a caller. The proof uses no
execution trace. An accepted publication excludes a blocked-group
witness in its projection. This statement requires faithful catalog
decoding, row coverage, payload skipping and interpreter correspondence.
It makes no claim about arithmetic results or completion.

[The source check](PsiSelfPublicationCheck.lean) exercises 48 publication
substitutions across both producers. Another 69 check command routing,
Build selection and activation, the exact written prefix, preparation,
and the lifetime of the checked verdict. A further 17 cover provider
identity, roster and record checks. These checks detect changes in
reviewed source. They run independently of the compiler and cannot
authorize a stale [host manifest](PSISYNC-MANDATORY.sha256).

### Self-host request admission

Ordinary source execution, the Build receiver and the saved runner pass
empty request tables. The shared interpreter can stage a request for
operation tag 35 before reaching its normal dispatch check. For the
same locally admitted catalog, `Reopen.local_count` derives an empty
table from the launch check. `selection` proves equality with local
dispatch at every position, including refusals. `every_step` ties
each reachable successful selection to the exact published slice, a
neutral tag and a local target for every direct call. This result has
no trace or schedule premise.

An embedding can separately supply a list of permitted call sites.
The counter alone cannot establish which sites occurred. A boundary
exit and a boundary call both contribute row 38.
[RequestIndex.exact](PsiRequestIndex.lean) combines the counter and an
independent ordered walk. Each boundary operation consumes the next
machine, operation and boundary triple. The selection scan requires
nonzero identifiers and a unique machine and operation pair. The walk
must consume the entire table. Each recognized operation accounts for
one nonzero row, so every other row must be zero. An extra exit or
callback fails even if the proposed table has the same length as the
obligation count. The empty-table case is equivalent to the original
bounded local scan.

The result assumes both scans describe the same complete graph, including
the globals and all dormant bodies. The source review exercises 22
substitutions in counting, indexing and selection. A separate 24 cover
instruction dispatch, request routing and wire tags. No theorem here
authorizes a nonempty embedding, implements its replies or proves that
its providers cannot block.

### Self-host instruction identity

The public runners pass one immutable semantic slice through the complete
module screen, indexing and dispatch. Both index and execution read the
same result declaration, tag, payload, suspension trailer, terminator and
assembly marker. The binder checks that the operation count and first
offset match the index decoder. Each fetch checks the live machine and
block, the machine's extent and the local callee when required. A refused
local fetch cannot consume work or advance a frame. Only the separate
request route can stage a host call. Synthetic handler tests first
require ordinary refusal with unchanged work and cursor, then invoke
the isolated handler from the test driver.

[PsiSelfFetch](PsiSelfFetch.lean) proves that the count-directed scan
covers the entire block through its exit. Every reachable frame, including
a saved caller, has a cursor obtained by replay from that block's first
instruction. Two such cursors with the same owner, block and remaining
count have the same byte address. The implementation can advance once
per instruction. It need not replay the prefix. A successful dispatch
requires a positive tag decision, an absent crossing or assembly marker
and a local target for either form of direct call. The decision excludes
all non-neutral arms of the ordinary wire projection. Independently,
reachability implies the complete, slot-free module check and exclusion
of a blocked-group witness in its rows.

[PsiSelfBytes](PsiSelfBytes.lean) derives the first position in each
block from the block ID and four-byte operation count in the same byte
list. The value binder must agree with the independent parameter walk on
both the first offset and count. The frame theorem reconstructs every
active and suspended cursor from those fields and its remaining count.
Block lookup and the parameter skipper remain trusted. The model reads
the operation or exit tag, IDs and optional fields. Successful dispatch places the
tag within the instruction, the absent marker at the computed end of
the payload and the next cursor exactly one byte later. A call reads a
nonzero eight-byte little-endian target entirely inside its payload.
[The source check](PsiSelfFetchCheck.lean) compares the positive lists
with the ordinary interpreter and the non-neutral tags with the wire
catalog. It checks the decision before charge and advancement. The
source check and file digests detect drift. They cannot verify the
behavior of a compiled binary.

The proof treats declaration and kind-specific payload skippers as
parameters. It requires faithful block and machine indexes, primitive
reads, immutable input, frame storage and handler effects. Local branches
may choose any indexed block of the same machine. A no-normal return
has no continuation. The result does not establish value semantics,
exact branch selection, cleanup behavior, fairness or termination.

### Rust publication and suspension cases

[PsiPortableProvider](PsiPortableProvider.lean) separates writing a
portable artifact from installing it. For a pending provider choice,
every candidate must resolve locally. Each synchronous service must exist
and have requirements, and every leaf must have local providers and no
nested services. Only serialization may use this exception. An unresolved
call still fails native admission and strict installation, even with a
captured installation. Replay checks the actual requested root and bytes.
Faithful projection of the catalog and rows remains a trust boundary.

[PsiDirectTransfer](PsiDirectTransfer.lean) checks a closed direct-call
graph independently. Every marked operation must match a unique site
and plan by operation, crossing and callee. All plans must be consumed.
Mandatory waits, unsupported exits, unresolved targets and illegal
atomic orderings fail. The checked stack model can recurse without
entering a wait. This result requires the stronger independent graph
check, including cleanup and exit targets. It does not justify the
separate caller-owned activation path. Ordinary control replay continues
to reject unrepresented crossings. Extraction, frontier and loan evidence
and correspondence with actual frame transfers remain open.

### Binding a provider plan to a publication

A compiler can produce the same semantic module in two distinct
publications. The Rust cohort constructor can also receive a root and
provider plan separately. An admitted module and a valid plan therefore
need one further check before authorization or spill. The plan must match
both the program identity and the complete manifest. Reload checks the
expected identities for the root and every component, then sends the
reconstructed roster through the same gate as an in-memory program.
The interpreter repeats its own check before dispatch.
The Rust plan uses the two digests and therefore relies on their
collision resistance. The Lean installation comparison checks bytes
as well.

The focused Rust regression compiles a real host provider. It rebuilds
a valid publication with identical semantic bytes and a different debug
section. The original plan loads and survives a round trip. The changed
publication fails both loading and spill with that plan. This regression
identifies a gap before dispatch. It establishes no past execution of
a mismatched program.

For `run --keep`, the compiler now retains `psi.identity` beside
`program.oterm`. The 66 bytes contain the little-endian vocabulary marker
(2 bytes), semantic fingerprint (32) and publication manifest identity
(32). The record confers no authority. Missing evidence prevents a
control result. An earlier run needs a fresh capture to qualify.

[PsiManifest](PsiManifest.lean) reads PSIART v4 with PSITERM 325,
vocabulary 143 and canonical empty optimization selections. It checks
section lengths, framing and the embedded identities, and recomputes
the semantic and manifest digests from the bytes. The latter includes
the optimization execution, optional debug section and publication
metadata and evidence. `exact` proves reconstruction of the entire
envelope and the two digest equations. The projection requires the
existing semantic decoder, evidence seal and section payload checks.
It cannot authorize a payload or establish digest injectivity.

[PsiCohort](PsiCohort.lean) requires at least one capture. Each installed
image must equal the publication byte for byte. Each identity record
must have the exact length and both recomputed fields. The control checker
uses the image returned by the installation check, with no second read
of its path. For two independently admitted installations, `paired`
also requires the same installation graph and a valid control decision.
It proves equal slot lookups and linked code, a start state for each
launch, and equal sets of reachable indexed VM states under the same
environment. Every such state excludes bad code, internal blocking and
reentry. This quantifies over the model's permitted executions. It does
not derive the production compiler or runtime from Lean.

A matching identity alone cannot prevent coordinated omissions from
the reports. In one real neutral fixture, a description of the entry
alone could replace all 31 machines in the VM, control, published report
and both dispatch reports together. The images and their valid identity
records stayed fixed. The earlier comparison then accepted one row in
place of 512. This is a verifier experiment with altered reports.

The control checker now independently decodes the publication's machine
directory and semantic entry. `roster` characterizes the exact match on
every installed program. `missing` excludes any different entry or
ordered list of IDs. `complete` proves that the checked control contains
exactly the directory's IDs in order and has the same length. The pair
theorem requires this check on both installations. The regression keeps
the original images and rejects both the single-machine reduction and
a coordinated addition of a fictitious 32nd machine. The separate
machine body check below binds each position within that directory.

The mandatory controls first accept a pair. They then change each field
in one record and in both records together, try empty, short and extended
records, and remove one record. The restored pair must pass again.

### Calls in the semantic proof scope

The directory can agree even when a caller names a different machine.
With all 31 machines and 512 rows intact, changing machine 2's call from
3 to 4 in the control, row layout and both dispatch graphs passed the
directory and identity checks. Both targets exist and the indexed VM
uses generic dispatch at that site. Only reports changed in this test.

[PsiExitBytes](PsiExitBytes.lean) now retains the callee declarations
from the PSITERM proof scope. The reader starts at byte zero and bounds
its reads by the semantic section. It rejects call binders, state and
operator references, static arguments and cleanup lists in this profile.
[PsiCallGraph](PsiCallGraph.lean) checks that each caller appears once
in order, that the complete callable map uses the supported machine and
boundary numbering, and that every target resolves. It selects the same
scope grammar as the ordinary catalog or the checked service Build.

For each caller, compare the ordered list of direct targets and the
ordered list of boundary IDs separately. Preserve duplicates and empty
lists. Seven machines in Construction interleave the two kinds differently
in their blocks and in the scope. A boundary ID identifies the requested
operation. The installed provider and its permission require the separate
link and service checks.

`exact` recovers the plan read from the publication. `changed` excludes a
different pair of target lists under the same profile and publication.
`preserved` proves that linking preserves direct calls, including calls
in dormant blocks. `paired` combines this result with the existing
publication, provider, reachability and safety guarantees for both
installations. A replay with checked control requires `targets=checked`.
The mandatory tests reject a changed target, a swap, and a change in
which target repeats while keeping the set of targets fixed.

The summary fixes the ordered targets in each category. It leaves open
the positions of the calls and how the two categories interleave.

### Synchronization control in machine bodies

Consider a dormant block containing local work, a call to machine 3
and a jump. Moving the call before the local work preserves the machine
directory, row count, ordered targets and all three generic VM slots.
The same publication could therefore explain two different control
reports under the preceding checks. The additional `control-bytes=checked`
requirement fixes the action at each program counter.

[The reader](PsiSiteWire.lean) starts at byte zero of the held publication.
It walks the [prefix](PsiSitePrefix.lean), the ordered invocation records
from the unoptimized behavior table and the [intervening tables](PsiSiteTables.lean)
within the semantic section limit. It reads every [machine body](PsiSiteBody.lean)
in directory order, including dormant blocks. Each machine's invocation
list must agree with the behavior records on block, operation or exit
edge, transfer kind and destination. A crash has only a block and a
terminal error action. The reader uses the serialized operation ID for
this comparison and the position within the block for VM fetch. The two
numbers can differ.

[Operations](PsiSiteOp.lean) preserve direct and boundary calls and
check atomic orders before projecting an access. [Terminators](PsiSiteTerminator.lean)
preserve jumps, both branch arms, switch destinations and exits.
[Contracts](PsiSiteContract.lean) supply the published blocking flag.
Unknown operation tags, suspension crossings, indirect calls outside
the profile and unsupported cleanup fail the read. Local computations
share a single action. No data equivalence or termination result follows.

The following results are in `Omega.Synchronization.Compiler.SiteWire`.

* [`call_target` and `target_origin`](PsiSiteCall.lean) relate operation
  transfers in both directions to a supported tag and the exact positive
  eight-byte target following it. Boundary completion edges are decoded
  separately by the terminator reader.
* [`exact`, `unique`, `refused` and `moved`](PsiSiteExecution.lean)
  characterize successful decoding, exclude a second description for the
  same bytes and profile, and reject a failed read or a different lookup.
  `fetch` gives the linked action at any PC, even in an unused block.
* `frames` establishes the decoded action and indexed VM selection at
  the current PC and every saved return PC of every modeled reachable
  state. `lazy_runs` allows an independent choice of validated translation
  at each step. At every such PC at least one choice exists and all
  accepted choices fetch the same byte-derived action. None can select
  an unbound slot. A rejected translation has no successor. The lazy
  model and the retained translation have the same reachable states.
* `paired` combines the frame result with the installation, identity, roster,
  call and control checks. Both installations have a start, agree on
  provider lookups, linked code and reachable states, and exclude
  `.badCode`, `.internal` and `.reentered` under the hosted contracts.
  The argument uses no execution trace.

Retained control replay and the loop and service translation checks
with an image require this comparison. A standalone call graph check
cannot establish executable identity. The reader stops after the machine
table. Whole-module validation, later layout and provider tables, the
correspondence of the live interpreter to the model and the behavior of
external providers still need independent justification. Neither the
receipt nor this theorem changes the admission paths in ordinary builds.

### Rust instruction selection and saved returns

A block with `n` operations has one terminator at position `n`. An
out-of-range lookup used to reach that terminator too. In a regression
test, a paused call with a deliberately corrupted offset returned success.
This test injects invalid private state. It does not show a program or
public input that can create that state.

The Rust interpreter now resolves a machine, a block and its checked
translation together. Missing translations cannot fall back to a second
lookup. The uncompiled representation is confined to test fixtures.
On both paths, instruction selection requires the active machine and
block to match. Positions below `n` select both operations at one index.
Exactly `n` selects the two terminators. A larger position fails before
work is charged. A pending effect or owned stop must identify the same
program, machine, block, operation and boundary. It cannot select the
terminator. The fast edge check resolves the destination by index and
compares its ID before transfer. Generic operand projection checks the
operation kind, identity, call targets, contract, suspension and atomic
event before dispatch. The projection may still change operand paths.

Ordinary unit, scalar and structural calls save the next position once
when pushing the caller. External completion, cleanup and nonreturning
calls use separate continuations. Parking a worker preserves its position.
The regression publishes the input before starting an instance. That
step matters because a test fixture alone disables compiled dispatch.
The test stops inside a callee with an empty block, then at the restored
caller. Both valid returns complete. Injecting an offset past either
terminator causes a persistent refusal with no additional work charged.

[PsiRustCursor](PsiRustCursor.lean) decodes the entire pure selector in
`source-rust/subsystems/interpreter/instructions/execution/cursor.rs`.
Its grammar fixes the signature and separates unsigned identifiers
from indices. Acceptance requires an exact byte round trip and a specific
typed expression. `exact` proves its result for all inputs under the
fragment's unsigned comparison semantics. `rejected` characterizes
invalid positions, including stale machine or block identities.

[PsiRustDispatch](PsiRustDispatch.lean) connects that selector to the
existing machine-body proof.

* `split_fetch` recovers the flattened instruction by indexing the
  operation vector and its separate terminator. `next_position` shows
  that a successful operation fetch permits an increment bounded by
  the vector length, selecting the next operation or the terminator.
* `fetch_exact` selects the source operation and checked translation at
  the same position. `step_exact` equates a step to the VM step for
  every reachable state, cache choice and execution input.
* `reach_iff` proves equality of reachable states in both directions.
  `all_runs` starts from a certified installation, checked control and
  machine bodies, and accepted selector source. It establishes a start,
  checks the current and all saved positions against the installed bytes
  and excludes unbound actions, bad code, internal blocking and reentry
  under the existing hosted contracts. No execution trace is required.

[PsiRustService](PsiRustService.lean) connects the same fetch to the
literal service Build. The action alone can lose information when two
host methods have the same synchronization classification. For each
slot read from the installed bytes at any current or saved position,
`provider_at` proves that the exact slot key has the same fact and
target in the installed table and the Build policy. It checks the exit
bit, excludes opaque and unbound actions, and shows that at least one
valid translation exists and every accepted one fetches the authorized
action. This still requires a checked service installation and machine
bodies. It does not derive the source program's calls from the Build.

The source semantics cover the pure selector. The surrounding Rust
must supply the correct IDs and lengths, maintain the stack, implement
translation validation, apply operand and alias rules, and propagate
errors faithfully. The Rust toolchain and the mapping from actual
dispatch to the modeled steps remain trusted. The source pins detect
changes to those implementations. This result does not extend the
restricted v6 source grammar or certify another execution family.

### Remaining implementation assumptions

The Rust implementation recomputes the decision in process. Lean
independently checks the finite decision rules and replays retained
installations. The [source pins](PSISYNC-MANDATORY.sha256) detect changes
to reviewed sources. They cannot establish that a supplied binary was built
from those sources. The Rust and Omega decoders, lowering, correspondence
of the reviewed code to the model, host implementations, toolchains,
loader and deployment remain trusted. Embedded instances require a bound
adapter contract. The raw resumable API cannot replace such a binding
with an arbitrary handler at each quantum.

### Diagnose a machine body refusal

Keep the original publication, library root and Build. A different SDK
can change scalar identities before the reader reaches the first machine.
From this directory, with the matching `PsiSiteWire.olean` and its imports
on `LEAN_PATH`, run the reader once on all saved images in a profile.

```sh
lean -DwarningAsError=true --run PsiSiteWireCheck.lean --probe output "$IMAGE" "$OTHER_IMAGE"
```

Use `plain` when there is no service Build. For a service Build use its
selected `exit`, `output` or `console` profile. A missing file or failed
read gives a nonzero batch result even when later images pass. Check
the first refusal against the pinned wire schema and test a malformed
variant of the same field. If reading succeeds, compare the control
report with the held bytes and recheck the installed VM. The probe skips
that comparison and issues no receipt. Full verification derives the
profile from the Build and checks the installations independently.

## Reproduce

The mandatory manifest matches [Omega 4829b146](https://github.com/CathedralOS/Omega/commit/4829b146a754f5d2c6e4407f8e30bce0464fe842).
From the proofs repository, set OMEGA to that checkout, OMEGA_BIN to its
freshly built compiler and OMEGA_LIBRARY_ROOT to its source/library directory.

```sh
python3 verify_soundness.py --synchronization
python3 verify_soundness.py --psi-mandatory "$OMEGA" "$OMEGA_BIN"
```

The second command checks the 210 source pins and runs
[PsiRustCursorCheck](PsiRustCursorCheck.lean) on the pinned selector.
For this historical manifest it verifies the SHA-256 of the manifest and
both [original source checkers](regression/4829b146) from
[omega-proofs 12d5c415](https://github.com/CathedralOS/omega-proofs/commit/12d5c4158412e5183ddcf55339932c198d51805f).
They check the compiler used by Construction, which predates the
separate package-review and reopening routes. Omit the binary argument
to check the historical sources and replay controls alone. The current
[CLI workload](PSISYNC-HOSTED-CLI.md#qualify-the-ordinary-rust-workload)
binds the Linux Rust release, published image and independently approved
receiver before comparing the direct and saved installations. A failed check never retries the historical policy.

With current Lean imports, the focused check from the synchronization
directory is

```sh
lean -DwarningAsError=true --run PsiRustCursorCheck.lean "$OMEGA/source-rust/subsystems/interpreter/instructions/execution/cursor.rs"
```

The mandatory command checks the reviewed Construction source inventory
and the source marker controls. Any drift requires a fresh source review.
It also mutates admission and invocation rules
and exercises mismatched images and provider substitutions. It reads
the driver test's 48-byte expected module and independently validates
it against the expression `19 + 23`. Every single-bit change must fail.
Run the driver test separately to compare the writer to that vector.
With a compiler argument it additionally checks fence refusal before ordinary publication,
run and retained run. It compares independent publication to direct and
saved execution of the launch-grant fixture and requires paired replay,
identical indexed manifests and a positive empty-table result.
It changes each of the 32 count bits. It also replaces the published,
direct and saved bytes together, while preserving the neutral reports.
Bad framing, a changed entry, an unsupported count, a real exit image
and an exit image with the count and the next four bytes cleared must
all fail. Synthetic graph fixtures must fail executable replay.

With the same issued publication, the verifier moves a dormant call,
redirects a jump, changes a return into an abort and switches the entry
block in both control and VM reports. Each altered report must fail the
machine body check. [The reader controls](PsiSiteWireCheck.lean) check
wrapping and saturating binary terms against malformed tags, widths
and child handles. They change operation tags, target bytes and the
suspension marker, then shorten the semantic limit at every byte of
the second machine while keeping later bytes in the buffer. Only
the checker reads these inputs.
The unchanged pair must still pass.

The process exit control uses the bundled system provider.
The verifier checks the service selection against the publication before
replaying both installations. It replaces the package key throughout the
publication and both retained images, substitutes the method contract,
and substitutes both together. The first two cases must fail specifically
at the provider package and contract checks. The combined change must
fail at the package check. The unmodified pair must still pass. Direct and
saved runs must both return 42. Removing the links, dropping a site,
reordering sites or changing the primitive's requirement must fail on
each of the three records. Stripping all three together and consistently
changing all three requirements are separate refusals. The executable
test changes the primitive's requirement in all three copies. It also
checks refusal by the ordinary loader before dispatch.
[The byte controls](PsiExitBytesCheck.lean) change each of the 64 bits
individually, reject ten malformed or truncated inputs and check that
an erased count disagrees with the original scope references.
The verifier also compiles and pairs the local import control and the
Dijkstra binary heap sample. The sample exercises a primitive before
its public use in the serialized order. The tests change the selected
entry, introduce a dormant blocking declaration, remove the image evidence
and mutate the source package while preserving the original control.
All eleven package changes must fail publication comparison and, when
the compiler is supplied, replay against the actual direct and saved
images. Without the compiler argument the verifier checks the sources,
models and synthetic refusals only.

Omit the workload path to survey `samples/programs` and `source/application`
with the local call and loop readers. The application census excludes test roots.
Every candidate must pass translation and both installation checks.

```sh
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN"
```

To qualify one or more workloads, supply distinct paths relative to the
Omega checkout. A single invocation shares the checked Lean modules and
the host review. Each root gets a private directory for its independent
publication and both installations. A comparison failure leaves the
batch unsuccessful even when later roots pass. A missing input or a
broken verification tool can stop the run. Count each result at the
level printed for that root.
`call-source=checked` certifies the restricted direct-call graph.
`loop-source=checked` certifies optimized local control under the
numeric library contract. Both require the source and the two installations.
`call-source=outside-...` identifies the first source refusal. In that
case a successful control check applies only to the installed image.

```sh
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" samples/programs/basics/standalone/main.omg
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" samples/programs/arithmetic/wrapping_collatz_max/main.omg
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" samples/programs/algorithms/dijkstra_binary_heap/main.omg
app=bootstrap/omega/construction
if ! test -f "$OMEGA/$app/main.omg"; then app=source/application/construction; fi
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" "$app/main.omg"
```

For example, on a host authorized for the reviewed console package,
check the interactive and output-only Builds together.

```sh
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" \
    samples/programs/basics/cli_mvp/main.omg \
    samples/programs/algorithms/topological_order/main.omg \
    samples/programs/arithmetic/led_mixer/main.omg
```

The workload check uses a sibling `build.omg` when present. It requires
independent publication, direct capture and saved capture of the exact
same bytes. Lean must accept both installations and their provider graphs
must agree. `directory=checked` binds both machine rosters to the
published directory. `identity=checked` requires both retained identity records
to agree with the same independently decoded publication.
The checker compares both indexed manifests and requires
all code positions to pass control validation. A launch missing its
provider fails this check. An application can pass direct admission
while failing paired qualification. For Construction first
[stage and review the console package](examples/construction-host/README.md).
Use the recorded library inventory and a host-authorized receiving lock.
Review changed source inputs independently. The one-unit work budget
measures admission only. The [Construction certificate](PSISYNC-CONSTRUCTION.md)
also requires `construction-waits=checked` for both installations and
documents a full direct and saved input run. This is separate from the
local call grammar and its published counts.

Run the interpreter and saved-Psi compiler package controls from the Omega checkout.

```sh
OMEGA_TEST_TIMINGS=1 "$OMEGA_BIN" run source/subsystems/interpreter/build.omg --tests
"$OMEGA_BIN" run --tests --group TrappingShiftTests::run --target linux_x86_64 source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/build.omg
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/full_native_pipeline/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/targets/wasm/build.omg --tests
```

The [older split review](PSISYNC-HOST-SPLIT.md) remains reproducible at
its pinned revision. Its ordinary fallback and workload counts are historical.

The 97 source pins cover the compiler snapshot from
[Omega #17498](https://github.com/CathedralOS/Omega/pull/17498). The
additional pins cover the byte reader, declaration wire reader and
interpreter frame storage. The review also covers upstream support for
projected element copies, a short-output refusal in the PE driver and
terminal crashes in the scalar native bridge. The latter still requires
a host exception contract. The bridge discards the specific crash cause.
Array layout, final native code and deployment remain outside the proof.

[PsiScalarOutput](PsiScalarOutput.lean) connects the ordinary `read_program`
roster to `SavedOutput.select`. This route checks the declaration IDs in order
and requires an explicit empty write frame on every checked body. A
missing frame can decode successfully. It cannot justify emission. The
operation scan accumulates trapping shifts across every block. A later
neutral operation cannot clear the result. `hidden_shift`, `bad_frame`
and `unsupported` cover every body in the roster, including dormant
ones. `no_blocked` transfers the existing absence result for an admitted
selection. The decoder, body boundaries, type checking and completeness
of that roster are explicit assumptions.

The scalar reader may narrow the call graph for a target contract.
It still screens the entire module catalog for synchronization before
returning a program. For the original scalar subset, `ranked` proves
that filtering preserves original machine IDs and order. The entry
must survive, every retained call must have a retained target and every
retained machine must satisfy the scalar checks with no pending seal.
An omitted machine needs no scalar representation. Its synchronization
effects still prevent admission. `both_safe` transfers the absence of a
blocked-group witness to both the full and selected projections.
This assumes accurate extraction of calls, seal owners and the selected
bodies from the same artifact. The selection algorithm and final machine
code remain unverified.

The canonical bridge now calls `read_for_native_admission`. It can
preserve a trapping shift for instruction selection. `strict_body`
proves that the ordinary reader still requires the original checks.
`native_shift` proves that a retained operation tagged 91 requires the
native route, a valid body, no explicit empty write frame, a declared
Trap bit on that machine and primitive 6 or 7. A different machine's
Trap bit cannot authorize it. `inspection` checks the original entry,
declaration order, closure of retained calls and the same full scan.
`inspected_safe` excludes a blocked-group witness in both the full and
retained effect lists. The correspondence of those lists to bytes and
the crash metadata still needs a faithful decoder. Neither this result
nor the Trap bit establishes that a native instruction was emitted.
The shift tests in this revision expect refusal at instruction selection
or earlier, with zero output bytes.

The native reader can also admit one or two crash predicates justified
by the unique incoming branch through a chain of jumps. `branch_ok`
establishes the arriving fact. `site_ok` and `claim_ok` require visibility
and agreement with the normalized predicate at the site. An ambiguous
predecessor or insufficient search fuel supplies no evidence.
`guarded_safe` keeps both absence checks from `inspected_safe`.
This requires faithful SSA, producer equations, incoming edges and guard
lists. The guard result concerns inspection only. It does not establish
the behavior of a generated crash instruction or extend linking.

[PsiScalarOutputCheck](PsiScalarOutputCheck.lean) compares pinned decision
points and rejects 85 changes, including a missing frame check, wrong
target, skipped call, wrong block for argument visibility, out-of-scope
guard operand or narrowed synchronization scan. The public
saved-program compiler now uses the same canonical bridge. The check
follows the original bytes, load limits and requested profile into the
bridge and checks that failures and mismatched fingerprints prevent
success. This source comparison cannot establish that the emitted machine
code preserves the program. The shared output
proof is independent of the artifact buffer size. The general Wasm
rejection test republishes a previously successful input with a
blocking contract and checks that module, component and WIT outputs
are untouched on refusal.

The direct driver tests cover the six supported native target profiles,
a byte-for-byte comparison of the 48-byte Wasm module, and refusal of
a blocking declaration in an uncalled machine. The Wasm test also
requires an unchanged destination on short output and unsupported
saturating arithmetic. The tests exercise the producers. They do not
prove refinement of the physical targets.

## Measured installations

### Checked selector and hosted installations

At the [tested Omega revision](#reproduce) the Lean selector check read
667 bytes, exercised nine branches and refused 245 changed expressions,
13 malformed sources and all 667 proper prefixes. The regular interpreter
suite passed 403 tests, including valid returns, corrupted caller and
callee positions, stale block and machine identities, projected calls
and atomic events. Its separate private entry RAM qualification needs
a direct placed input on the entry. The hosted sample now passes a
borrowed view to a helper after entry. When run separately, the qualification
failed to find a direct placed row in that sample’s CLI publication.

The bundled exit-only Build initially failed with `wrong provider package`.
With the same compiler, source and project directory, the earlier
[Omega SDK](https://github.com/CathedralOS/Omega/commit/05c825f6d0cf648ef552a4f30f050f96a62c4084)
reproduced the previous package key and method contract. The new SDK
retained the 413 original source files byte for byte, including all 275
system files. It added `math/real_addition.omg`, `math/real_multiplication.omg`
and `proof/affine.omg` under `core`. The provider package identity and
method contract changed together. The exit-only checker now requires
the new pair. It refused the previous full publication and all three
coordinated substitutions. The unmodified current pair passed before
and after the substitutions. The console and output profiles still use
their separate reviewed package.

[Omega #18165](https://github.com/CathedralOS/Omega/pull/18165)
landed in [c10f4827](https://github.com/CathedralOS/Omega/commit/c10f4827e36713ca458785ec42f57318be6c7c29)
with the same Rust interpreter. Six self-host files and the reviewed
SDK file `core/math/real.omg` changed independently between the tested
revision and that merge. The focused Rust selector, self-host fetch,
publication and scalar output checks passed on the merge. The complete
manifest and provider qualification below apply to the tested revision
only. The manifest check refuses the changed sources.

A fresh Linux x86-64 Construction publication matched the prior
64,418,594-byte image and both new installations. Its SHA-256 was
`751d60374fa659429cf179384429257887e11ae5e78a71bfad89b325546ae8b2`.
With the [reviewed console package](examples/construction-host/README.md)
and receiving lock, the checker verified the service Build, 13 boundaries,
665 machines, 25,316 blocks, 137,363 instruction positions and 14,097
direct calls. The initial launch budget was one unit. The receipt included
`call-source=outside-build`, which remains correct for the local grammar.
The [Construction check](PSISYNC-CONSTRUCTION.md) subsequently qualified
the same image with the separate source marker and service checks and
two full launches on a valid input. Successful completion on that input
is a test result. The safety theorem requires no completion premise.

Standalone and Wrapping Collatz Max passed paired local source checking
(2 of 392 program roots and 0 of 2 application roots). The first program
refusals were 386 unsupported Builds, three missing Builds and one
unsupported product. Both application Builds fell outside the local
grammar. The [separate Construction check](PSISYNC-CONSTRUCTION.md)
now follows the marked call from `entry_start` into `input_reader.omg`,
checks all six recursive groups, and identifies every modeled pending
read or write under the authorized console provider. It requires both
the reviewed application and the checked installation. It adds no local
call-grammar or self-host credit.

### Machine body and control comparison

The earlier comparison used the Linux x86-64 compiler at
[Omega 05c825f6](https://github.com/CathedralOS/Omega/commit/05c825f6d0cf648ef552a4f30f050f96a62c4084)
and the 195 source pins reviewed at that revision.
On the issued 31-machine image both original installations passed before
and after the four coordinated control changes were refused. The reader
refused 11 changes in the body and all 723 shorter section limits for
the second machine. On Wrapping Collatz Max, swapping both branch arms
and their VM indices kept the two reports consistent. The machine bytes
alone ruled out that pair. The unchanged pair passed with 668 sites and
the loop source check. With the staged output library, LED Mixer passed
service translation with 113 machines and 1,398 sites. Its saturating
addition in a scalar invariant precedes the machine table. The reader
requires both operand handles to reach the next field correctly.

Across 392 program roots and two application roots the paired local
source results were unchanged. Standalone and Wrapping Collatz Max
passed. The first refusals for the other samples were 386 unsupported
Builds, three missing Builds and one unsupported product. Both applications
were outside the local Build grammar.

The retained Construction pair below passed with the same publication
digest and a new independent check of all 137,363 sites. Fresh ordinary
direct and saved installations with the reviewed console library and
receiver lock also matched that fixed publication. Reusing a byte-identical
Build from a different project directory failed with `wrong project owner`.

```text
serial-pair rows=137402 directory=checked identity=checked targets=checked control-bytes=checked service-build=checked exit-bytes=checked control=checked
```

The extra 39 rows are blocking declarations. The service Build and
installation checks leave the application source proof open.

### Complete publication records and machine directories

The ordinary invocation checks below used the Linux x86-64 development
compiler built at [Omega 5ea85386](https://github.com/CathedralOS/Omega/commit/5ea85386057bb45f21fba89bdd610491ed82dbc1)
in [Omega #18028](https://github.com/CathedralOS/Omega/pull/18028).
The next commit on the branch changed only skill documentation.
The final source pins follow the merge. Two pinned self-host publishers
changed on main to support structural parameters in declaration order.
They still submit the resulting bytes to the same whole-module check.
The publication and parameter encoders themselves remain trusted.

After the merge, a fresh build at `05c825f6d0cf` passed the mandatory
checks and all nine tests in `PublishCanonicalPsiartTests::run`. Its
direct and saved Construction launches passed against the fixed
pre-merge publication with the same directory, identity, service, exit
and control checks. The call summary check below then used the retained
pair and the same independent publication. A broader
`ResolvePipelineTests::run` on an earlier baseline reached its
1,450-second limit without a verdict.

The restricted source theorem admitted 0 of 392 program roots, 0 of 2
application roots and 2 of 1,592 specification roots. Separately, paired
local-source checking admitted Standalone and Wrapping Collatz Max
(2 of 392 programs and 0 of 2 applications). Of the other program roots,
386 first failed the local Build grammar, three lacked a Build and one
had an unsupported product. These classifications do not establish
that any rejected program deadlocks.

Construction used the [reviewed Linux console installation](examples/construction-host/README.md).
The current application changed two Alpha implementation files since
the preceding paired run. The Build, application entry, staged library,
package key and authorized receiver lock were unchanged. The fresh
64,418,594-byte publication matched both installed images byte for byte.
Its SHA-256 in this checkout was
`751d60374fa659429cf179384429257887e11ae5e78a71bfad89b325546ae8b2`.
The installed pair had 665 machines, 25,316 blocks, 137,363 control
sites and 14,097 direct calls. Independent rechecking of the retained
pair returned the following result.

```text
serial-pair rows=137402 directory=checked identity=checked targets=checked service-build=checked exit-bytes=checked control=checked
```

All 14,097 direct calls and 23 boundary calls matched the per-caller
lists. Replacing a single boundary 4 with boundary 2 in the control
failed at the target check even though the same service policy permits
both. The original service translation passed with 13 declarations.

This is a Build and installation result. The complete application still
reports `call-source=outside-build`. The one-unit budget obtains the
installation. It does not supply a trace hypothesis, prove completion
or establish instruction-by-instruction preservation from source.

### Exit declarations

On Linux x86-64, Dijkstra binary heap passed direct and saved
`exit-bytes=checked` and `control=checked` on the 502,886-byte image.
It has 63 machines, 277 blocks and 996 sites. Its exit order is
`2:1,1:1`. The smaller bundled service test has the opposite order.
Dijkstra still reports `call-source=outside-build`.

### Service selections and control

On Omega `063deff33b65`, the survey examined 392 program roots and two
application roots. The selection counts only measure the literal Build.
Four additional sample Builds used an entry outside this profile.

| Corpus | Exit | Console | Output only | Other entry | Unsupported Build | Missing Build |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Programs | 27 | 196 | 18 | 4 | 144 | 3 |
| Applications | 0 | 1 | 0 | 1 | 1 | 0 |

Of the 18 output-only selections, eight passed independent publication
and both installations. Seven failed publication review and three failed
compilation. These counts use the reviewed library. The 241 selected
sample Builds have no blanket claim about source semantics or execution.

| First outcome | Samples under `samples/programs` |
| --- | --- |
| Paired service checks | Topological order, LED mixer, three operating envelope reproductions, range-only localization reproduction, Bombe and Enigma |
| Boundary roster outside the 13 declarations | Clearance route planner reproduction (2), laminate float store (16) and runtime projection (14) |
| Unsupported metadata | Fixed-limb bignum (scalar domain pair), brightness control (sum clause), disjoint union find (nonempty table), expression parser (unexpected tag) |
| Compilation refused | Invalid Pareto and spectrometer examples, principal component feature bound |

The following are separate measurements on Linux x86-64. Each used the
reviewed console package. Independent publication, direct and saved
images were byte-identical within each row. Both installations had
identical VM manifests and agreed on the reviewed dispatch graph.
They passed the service, exit and control checks. The standard SDK's wider table has no such receipt.

| Program | Bytes | Machines | Blocks | Sites | Rows | Typed boundary sites |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Construction | 67,026,256 | 628 | 24,112 | 137,651 | 137,690 | 23 |
| CLI MVP | 661,515 | 97 | 393 | 1,315 | 1,328 | 10 |
| Topological order | 1,003,802 | 137 | 628 | 2,043 | 2,054 | 10 |
| LED mixer | 718,576 | 113 | 435 | 1,398 | 1,409 | 13 |

The Construction image had SHA-256
`3f32c87d4e24d341ffe9f43b26f653bb803ab1d6515376096240c97136249dbc`.
The receiving host used its existing reviewed console supplier lock.
The application was compiled from the seven files at the measured
revision. The lock establishes no source proof for those files. The
launch probes stopped at the one-unit budget. The restricted v6 count
remains zero of two application roots.

[PsiOutputExamples](PsiOutputExamples.lean) checks that the reference
reader rejects changed targets, access modes and truncations. Two
matching dispatch reports can agree on an added host read. The typed
graph test accepts this coherent substitution. The Build and installation
check refuses the same pair. A second fixture changes the LED mixer
scalar identities, carrier types and completion records.

The mandatory controls use the console sample to exercise a missing or
wrong Build, a dormant offer and 24 coordinated changes across the
publication and installation. The separate exit fixture checks 83
publication mutations and substitutions of the selected entry in the
Build and in all three images.

### Local source coverage

At Omega `063deff33b65` on Linux x86-64, the two disjoint local source
readers together qualified two samples in 392 and zero applications in
two. The plain call reader qualified Standalone. The loop reader qualified
`samples/programs/arithmetic/wrapping_collatz_max/main.omg` with its
unchanged Build. Of the other samples, three lacked a Build, 386 were
outside the local Build rule and Round Robin Jobs used unsupported product
syntax. These counts remain separate from service installation evidence
and the restricted v6 source inventory.

The loop publication had 51 machines, 212 blocks, 668 control sites and
94 direct calls. The verifier related 165 instruction and continuation
pairs to 12 source states. The 260,901-byte publication and the installed
images had SHA-256
`7841440649ad51dd5f24e3b7fce10152332e8a29f61f350683912324abb31f17`.
The VM manifests and dispatch records also matched across the two paths.
Each installation probe used one work unit. No completion trace is needed.

[The source controls](PsiLoopSourceCheck.lean) include an independent
second program and 60 negative inputs. The integration controls reverse
a branch, redirect a helper, change operation order, erase a transfer,
substitute an unconditional cycle and alter dormant sites. They also check
that two well-formed loops cannot exchange the tested control when their
operators differ. Changes to the library inputs fail before publication.

### Earlier local call packages

On Linux x86-64 with Omega `e2be2ab84d3`, the call package
survey classified all program and application roots. A root outside the
grammar has no call ticket. The table gives the first reason encountered
in this profile. A different profile may still accept the same workload.

| Corpus | Missing Build | Unsupported Build | Unsupported Product | Candidates | Paired |
| --- | ---: | ---: | ---: | ---: | ---: |
| Program samples | 3 | 386 | 2 | 1 | 1 / 392 |
| Applications | 0 | 2 | 0 | 0 | 0 / 2 |

The standalone sample has one user machine and no user calls. Its full
image has 31 machines and 52 calls. The mandatory integration control
compiles a separate package with three user machines and four user calls.
Both imported files define `worker` and one file reuses the root's alias
for a different file. Its full image has 33 machines and 56 calls.
Both images passed independent publication and direct and saved replay.
The control is excluded from the corpus counts.

### Historical Construction measurements

At Omega `94c1481e6fb4` on Linux x86-64, the unchanged Construction
application passed paired control validation with the
[reviewed console package](examples/construction-host/README.md).
This package has a different identity from the standard SDK. The
application was published anew with that package and launched from
the same seven source files. The receiver selected its own reviewed
lock by path and BLAKE3 digest.

| Installation | Bytes | Machines | Blocks | Direct calls | Sites | Rows | Obligations | Direct | Saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| Standard SDK | 68,063,699 | 809 | 22,539 | 13,618 | 136,103 | 136,205 | 166 | Checked | Missing provider |
| Reviewed console package | 66,036,818 | 555 | 21,479 | 13,335 | 132,683 | 132,722 | 62 | Checked | Checked |

With the standard SDK, the checker retained 44 unbound call sites
across 39 unreachable helpers. Neither an absent lock nor the other
package's lock could supply its required console providers. With
the reviewed package, the independent publication and both retained
images had SHA-256 `c0747816f161f24cd8d46e6fa77f4dc7ba086c00e0d0b8a156da57951a8edc82`.
The provider tables and VM manifests matched byte for byte. Changing
the lock pin prevented dispatch. The host still has to implement the
declared service contracts.

Both launches used a budget of one work unit. The checked result
concerns every permitted state of the modeled installed VM. The
measurement covers one application and does not establish that it
completes or that its source lowering is correct. The restricted v6
source count remains separate.

### Samples

On Linux x86-64 at Omega `a70629a4eb94`, independent publication,
ordinary source launch and saved launch agreed for both samples. Lean
checked every position of the indexed translation, including generic
sites. The launch-grant source fixture also passed the paired check
with 512 sites.

| Program | Bytes | Machines | Blocks | Direct calls | Sites | Boundary obligations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Standalone | 160,985 | 31 | 138 | 52 | 512 | 0 |
| Dijkstra binary heap | 502,886 | 63 | 277 | 101 | 996 | 2 |

A separate untruncated Dijkstra test returned the expected exit code
154 with 2,652 work units on both paths. The executable, dispatch and
VM manifest matched byte for byte. With the executable fixed, changing
a direct call to a local operation, redirecting a call to another valid
index, swapping the conditional arms, changing a provider slot, naming
an absent case target, altering the entry or truncating the manifest
each caused refusal. Neither a completed test nor its work count enters
the theorem.

The restricted v6 source measurement at this revision still accepted
0 of 388 program roots, 2 of 1,592 spec fixtures and 0 of 2 application
roots. The hosted results above begin at published Psi and give no
additional credit to the source measurement.

### Earlier installation measurements

On Linux x86-64 at Omega `17ed8c04b8a`, the standalone sample matched
on both paths with 160,985 bytes, 512 rows and zero obligations. The
Dijkstra binary heap sample matched on both paths with 502,886 bytes,
996 rows and two boundary obligations. The launch-grant source control
passed with 512 rows. Its separate Build requests ProgramLaunch and
correctly fails without that permission. These are selected controls,
so no fraction of the full program corpus follows from these counts.

On the same revision, Construction published 67,681,859 bytes with
133,907 rows and 166 obligations. The direct installation matched.
The saved launch had no host provider for console input. A separate
offline package review of Construction for Linux x86-64 stopped before
issuing a lock. Publication of the bundled `system` package failed on
its global callback declaration (machine 0, tag 152). The workload
command therefore exits unsuccessfully for that bare saved image.
One application passed direct admission and zero passed paired
qualification out of one tried. Resolving this requires a checked
provider installation that meets the callback policy.

### Earlier measurements

The Linux x86-64 compiler built from Omega `3ae790574a6` refused the
atomic Boolean store before publication, direct execution and retained
execution. The launch-grant fixture passed direct and saved installation
replay with 512 rows.

The same build published 67,681,859 bytes for
`source/application/construction/main.omg`. Its report contained
133,907 rows and 166 obligations. Independent replay matched the direct
installation to that publication. The bare saved image was refused for
a missing provider. This gives one checked direct installation and zero
paired installations out of one application tested. The one-unit execution
budget tests admission only. No execution to completion or corpus-wide
acceptance rate is implied.

## Earlier integration controls

On the Linux x86-64 build based on Omega `e2211d315f2`, the launch-grant
fixture passed paired replay with 512 rows. The atomic Boolean store
fixture contains a fence (tag 76). The compiler refused publication,
inspection with output, direct run, retained run, native Linux x86-64
build and Wasm build. The output check preserved a pre-existing image.
An older saved copy remained inspectable and was refused for ordinary,
retained and batch execution. The saved copy was produced by the previous
compiler before the mandatory publication check was added.

A separate native positive control (`loop_branch_relaxation_ranking`)
built and exited 0 on that earlier revision.
