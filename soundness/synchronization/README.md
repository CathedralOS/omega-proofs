# Deadlock freedom for closed workers

[PSISYNC v6](PSISYNC-V6.md) compiles a restricted Omega source profile
through verified admission. It records [coverage and remaining trust](PSISYNC-V6.json)
and checks the self-host target gates against the compiler sources.

[PSISYNC v4.2 and v5](PSISYNC-PARALLEL.md) run dedicated worker threads
on Linux x86-64 and AArch64 LSE under explicit memory and host contracts.
The extensions include [scoped locks and repetition](PSI_SCOPES.md)
and [direct Lean checks of the remaining dispatch wrappers](PSI_GUARD_RESIDUAL.md).

[PSISYNC v4.1](PSISYNC-V4.1.md) supports all seven structured operations
across 2–16 cooperative workers on one Linux x86-64 execution thread.

For the restricted Linux x86-64 backend, see [PSISYNC v4](PSISYNC-V4.md).
It validates each proposed ELF against the frozen v3 kernel.

For production execution, use [PSISYNC v3](PSISYNC-V3.md). It binds the
complete input and deployment generation to a certificate and requires
admission before the first guest step.

For the executable guarantee, start with [PSISYNC v1](PSISYNC.md).
[PSISYNC v2](PSISYNC-V2.md) adds conditional lock attempts, nested
callbacks and explicit preemption sites in a separate kernel.
The checker, interpreter and byte-level admission theorem build without
either compiler. The general compiler comparisons below have a wider
scope and still require additional refinement proofs.

A running thread can hide a deadlocked group. The theorem in
[Workers.lean](Workers.lean) quantifies over every group of workers in
every reachable state. It covers any finite number of workers and every
interleaving admitted by the step rules.

Run the checks with the Lean version pinned in this repository.

```sh
python3 -B verify_soundness.py --synchronization
```

The command rebuilds the modules in a temporary directory, treats warnings
as errors and checks the axiom report for each main theorem. The regular
soundness run includes these checks. No Omega build is needed for this
focused command.

## What the proof establishes

The worker language has exact lock and signal identities, exclusive
acquisition and release, nonblocking attempts, nondeterministic branches,
latched publication, waiting and exit. It starts with empty hands and no
published signals. The checker takes either a rank table or a table of
acquisition edges. Execution does not consult either table.

* `Workers.preservation` proves that any permitted step preserves the
  checker invariant. In particular an unsuccessful attempt adds no hold.
* `Workers.blocked_acquisition` proves that every blocked worker in a
  closed group is trying to acquire a lock held inside the group. Every
  lock it currently holds has a checked edge to the requested lock.
* `Workers.deadlock_free` excludes a nonempty closed blocked group.
  A stranded exit, impossible release and unfulfilled signal wait all
  count as blocked. In a group of workers waiting on locks, following
  the actual holder would require a strictly descending chain of ranks.
* `Workers.progress` constructs a possible next step whenever any worker
  has code left. It gives no deadline or scheduling fairness guarantee.

[WorkerKernels.lean](WorkerKernels.lean) checks edge coverage for each
branch and each outcome of an attempt. It combines that check with the
Rust rank checker or the compact alias and elimination checker. The two
deadlock freedom theorems now apply those algorithms directly to reachable
worker states. Even a waiter with empty hands must have a blocker inside
the group. Following the blockers would give a closed chain of held locks,
which each algorithm excludes. The proof uses exact lock identities and
allows conservative extra conflict edges. Mapping real Omega code to
these workers, including the identities, remains a separate obligation.

`Workers.instance_ordered` lifts any of the class orders to individual
resources. Within one class each nested blocking acquisition must strictly
increase a bounded rank. Between classes it must follow a checked class
edge even when both instances have ranks. A chain must eventually leave
each class, so a closed chain would contradict the class order.
`Workers.instance_deadlock_free` applies this result to all worker schedules.
Each instance needs a stable identity, class and rank across workers. A
local comparison of two arbitrary integers does not establish that mapping.

## Connecting compiler stages

[Refinement.lean](Refinement.lean) gives the obligations for a compiler
pass, interpreter or backend. For each implementation state related to
a model state, one implementation step must match zero or more model
steps. Each blocked participant and its set of blockers must map to a
blocked participant in the model. One mapping must work simultaneously
for every participant and every candidate group at that pair of states.
Different participants may map to the same logical worker.

`Refinement.compose` composes these proofs across stages.
`Refinement.preserves` transports freedom from blocked groups back to
the implementation, and `Refinement.compiled` applies it to the worker
checker with any of the proved orders. Even identical step relations
do not suffice on their own. A negative example has identical paths
and one extra stranded participant in the implementation.

These are conditional theorems. Neither compiler has supplied such a
simulation for its entire pipeline. The worker model covers a subset of
Omega, so other protocols also need a suitable model and progress proof.

## Checking lower-level facts

The lowered self-hosted checker also has a 16-bit graph, distinct from the
compact 64-bit checker. [Order.lean](Order.lean) verifies rank descent on
each original edge regardless of how the rank table was built. A repeated
worker label cannot exempt an edge from this check. [Extraction.lean](Extraction.lean)
checks the graph against each path in a structured worker program by
tracking the held-lock mask. An acquisition requires adding every applicable
edge to leave the table unchanged. It proves that this test implies
edge coverage and that checking a union of holds covers both incoming
paths. `Replay.published_order` applies both proofs at publication.

[Holds.lean](Holds.lean) models a control-flow graph with branches,
back edges, blocking acquisitions, attempts and stores. Two predecessors
can hold one resource under different conditions. The proof checks exact
membership after insertion and a successful bounded merge. A store
can remove a hold only when its condition is known to be false. Applying
the store after merging gives the same possible holds as applying it on
each predecessor and taking the union.

For a stable table, `Holds.path_covered` proves coverage by induction on
every reachable execution prefix, including repeated loop iterations.
`Holds.no_closed_wait` combines that invariant with `Workers.NoChain` to
exclude a closed group waiting on exact locks. Three theorems discharge
this premise. They cover Rust ranks, the self-hosted 64-bit layer check
with alias expansion and the 16-bit publication check. The same loop
example uses all three representations. A compact table whose count
excludes the target lock fails coverage. The proof accepts an
overapproximation of the reachable states. It does not require the
workers' prefixes to be executable together. The compiler still has to
establish the table, graph and identity mapping for a real product.

`Holds.published_mixed` allows a group to contain both ordinary waiters
and threads that cannot resume until their interrupt handlers acquire a
lock. In the second case the suspended thread need not issue a request
of its own. An exposed lock and the handler request induce a strict
decrease in the same order as an ordinary wait. This theorem assumes
each such exposure and request is represented in the interrupt summary.
It does not classify other reasons a handler might fail to return.

For the conservative self-hosted scan, `Holds.held_acquired` derives
exposure from the graph itself. Every reachable hold comes from a
blocking acquisition or a successful attempt in the scan, regardless of
the mask annotation at that site. `Holds.published_scan` then excludes
a closed group even if no exposure information is supplied for the
suspended worker. A handler waiting on a member's lock contradicts
disjointness because the owner acquired that lock. The theorem still
needs a complete graph and a handler mask covering every real request.

The worker rule for signals is conservative. It requires a preceding
publication by that worker on the path to the wait. The operational
semantics allows another worker to publish too. More general cross-worker
dependencies have separate proofs below.

## Unfinished calls and waits

[Continuation.lean](Continuation.lean) models the fallback when a checker
can no longer follow private storage exactly. A resumed call can revisit
a block with a different counter and then return to a wait in its caller.
The input must include the remaining operations of every unfinished frame.
A scan starting at operation five contains no evidence about operations
zero through four.

The table key is the machine, block and first remaining operation. A scan
can reuse an entry only when every place previously assumed to be shared
is still known to be shared. Otherwise it checks the intersection and adds
the resulting successors to the worklist. `Continuation.accepts_cover`
derives coverage and successor closure from a finished scan starting with
an empty table. `Continuation.suffix_safe` then rules out a stranded wait
along every finite continuation path, including paths that loop. This
assumes a sound local check under the recorded facts and complete successor
generation. It does not show that every Rust call or cleanup implements
those assumptions.

The allocation model in `Continuation.Homes` treats local and exclusive
allocations as numbered homes and a shared input as an external home.
`mark_sound` proves that handing off a choice or a projected field
cannot expose an unrelated allocation in the model. `selected_sound`
then establishes that every selected candidate is exposed or is an
external input at a library boundary. These proofs require a complete
choice set, faithful allocation IDs and a real handoff covering the
entire home whenever the worker takes a whole reference.

The Rust fallback can use sharing to pass responsibility for a retry to
a wider protocol check. If two edges pass different allocations to the
same formal, exposing that formal says nothing definite about either
source. `Continuation.all_whole` proves that a surviving parent requires
the same whole borrow on every incoming edge. A missing, projected or
owned input makes promotion impossible even if later inputs agree.

`Continuation.Aliases.no_false_sharing` instantiates the suffix theorem
for parallel block arguments. It tracks allocations separately from
place IDs. A back edge can pass the previous allocation as a parameter
and immediately allocate a fresh object under the old ID. The transfer
clears facts for all destination definitions and reads the actuals in
the predecessor. It preserves the required sharing facts along arbitrary
paths given accurate definitions, borrows and a stable set of exposed
allocations that can grow. A shared allocation alone proves no wake.

The source comparison checks the Rust cache key, reuse, intersection,
allocation and candidate tests, parent merge, whole borrow and edge
transfer. It models map keys as list
elements and assumes faithful lookup, iteration, removal and insertion.
It does not verify how all argument paths or worker effects are computed.

For the self-hosted local leaf rule, `Continuation.worker_not_leaf` rules
out a live task or activation boundary anywhere in the scanned list.
`Continuation.checked_exact` reduces the closed replay scan to that
same rule with matched unit calls masked out. `Continuation.leaf_exception`
proves that a live reentrant instruction omitted in an accepted leaf
must be a direct call with matching arity and a single owned, live
return of unit. The source check requires closed mode, checked progress
and a body match before allowing this exception. The proof assumes the
image represents the actual callee and the body match is faithful.

`Continuation.Forward.bounded` bounds every execution prefix in the
modeled graph by a decreasing rank. Each instruction consumes a position
or jumps to a later block. The comparison checks call classification,
the leaf condition, jump targets and both arms of branches. This assumes
the scanned blocks contain all executable instructions and that the
modeled steps account for every transfer. A target can still need a
separate proof for assembly, providers and implicit runtime operations.

The self-hosted checker follows a deterministic private replay.
`PrivateReplay.reaches_root` proves that success requires a root return
within the remaining budget. Every intermediate position must be valid.
The comparison checks the step and depth bounds, the root test and the
decision to continue, return or fail. It treats the code bounds as a
single input and assumes that only a valid root return can finish
successfully. A replay of one possible schedule cannot establish that
storage is private.

`Continuation.compiled` and `PrivateReplay.compiled` apply the same
preservation rule as the worker model. These two models represent one
private participant. The required simulation must cover the selected
entry, every transition and any concrete blocked group. Proving this
for compiled code includes justifying all claims of exclusive access.
Shared storage needs a model of interference or a separate proof that
interference cannot change the outcome.

## Other checked rules

| Module | Proven result | Input that the compiler must justify |
| --- | --- | --- |
| [MaskEvidence](MaskEvidence.lean) | Both states are possible on entry. A restore can enable interrupts but does not prove a wake. The union of claimed and observed locks covers every acquisition. The Rust mask join and exit rules preserve coverage along every path in a stable graph. | Exact opcode classification, complete CFGs, faithful provider effects and exit summaries. The saved state model abstracts hardware and placement. |
| [Interrupt](Interrupt.lean) | Every recorded exposure and handler request survives accumulation. At publication the masks are disjoint and each possible interrupt acquisition strictly decreases the combined rank. | The summary covers all possible held locks at every unmasking point and the requests of all installed handlers. Lock IDs denote exact classes 1 through 15. |
| [Holds](Holds.lean) | A checked stable table preserves possible holds through joins and stores. Together with strict lock ranks it excludes closed lock waits. | The graph and table cover the real control flow and all possible acquisitions. Identities, store targets and interpretations of condition identifiers are exact. Incomplete merge results are refused. |
| [Order](Order.lean) | Every admitted edge among IDs 1 through 15 strictly decreases an unsigned rank. Applied to a covered worker program this excludes blocked groups. | An exact lock identity per bit, and a graph that covers the required edges. |
| [Extraction](Extraction.lean) | The path checker with 16-bit masks establishes coverage for the structured workers. Releases remove exactly one owned lock. | The program represents all workers and control choices. The compiler's fixed point must cover each path, including loops and exceptional transfers. |
| [Entry](Entry.lean) | All appended bodies agree on the replay root. Successful Psi, hosted native and Wasm entry checks preserve a required root and require a live entry. | A reset starts with no bodies. Counts, the native binding flag, table lookups and the current root are faithful. Each append and launch uses the corresponding check. |
| [Replay](Replay.lean) | For a verdict bound to a nonzero entry, publication preserves the entry, declaration and all fields of the modeled body. The comparison of the three live slices is exact. | The slices are complete and correctly selected. Narrowed fields are in range, program tables stay fixed and all relevant behavior is represented. |
| [Admission](Admission.lean) | Under the modeled publication rule, a live read in the encoded body requires a closed verdict and either a forward-only leaf or an active replay covering that declaration. Retention alone is insufficient. | The supplied code, liveness, forward control and call facts are accurate. The driver enforces the modeled paths and supplies the successful replay for this product. |
| [Atomic](Atomic.lean) | For each of the five lowered atomic opcodes, packing the order, addressing mode and event preserves whether the operation observes memory. The countdown scan omits no supplied read or call. | The instruction count covers the live body. The live flags, calls, addressing mode, and tag selection describe the program being emitted. |
| [Readers](Readers.lean) | Starting with an empty bitmap, lookup succeeds exactly for valid declaration IDs in the recorded trace. The indices range from 1 through 4095. | The trace records actual readers of the selected product, and the driver reuses the result only for the same behavior and entry. |
| [Wire](Wire.lean) | An accepted publication verdict has no pending instruction. A successful traversal and in-place sweep bound atomic observations through branches, calls and worker interleavings. This excludes unbounded observation retries while allowing computation to diverge. | Decoding, target resolution and observation classification must include every runtime observation, worker and continuation. The array queue must implement the modeled traversal. |
| [LockKernels](LockKernels.lean) | Strict rank checks over indexed slices exclude closed lock chains. The compact 64-bit implementation model preserves both orientations of alias evidence through expansion and elimination. | Lock identities, the original acquisition edges and possible aliases. |
| [Wake](Wake.lean) | A certified store, fetch-or or fetch-and establishes the requested predicate for every prior 64-bit word. For a returning handler the final live effect on the exact cell suffices, even with erased writes and intervening writes to other cells. | Complete handler trace, cell identity, predicate and effect extraction, no unmodeled interference. |
| [Ownership](Ownership.lean) | An accepted stable absence mask proves that every reachable release has ownership, including after ignored attempts and joins. | Exact lock identities, all control edges, and the correct ownership change on each edge, including the final release of a ranked class. |
| [SignalPaths](SignalPaths.lean) and [SignalMasks](SignalMasks.lean) | An accepted stable missing-signal analysis implies every reachable wait on the selected signal is ready, even across loops. | The actual control flow, publication and wait sites, and a nonresettable signal. |
| [Deadlock](Deadlock.lean) | A lower-ranked enabling alternative for each action excludes closed blocked sets. Replay works for monotone dependencies. | All actions and alternatives, joint prerequisites, and genuine initial facts. |
| [Capacity](Capacity.lean) | Charging the maximum possible retained permits of each peer bounds the sum in every covered parking configuration. Earlier pool settlements cannot be mutually circular. | Exact capacities and owner demand. Each peer table must include every possible terminal hold and blocking stop. |
| [PeerStops](PeerStops.lean) | For a linear protocol, scanning the running maximum gives the same bound as enumerating all candidate stops. The bound covers every admitted combination of stopped peers, including terminal holds and timeout alternatives. | Correct projection of steps, permit balances, guaranteed signals, possible earlier publishers, and peer lists. |
| [Composition](Composition.lean) | The combined certificate rules out mixed closed groups of unavailable actions and capacity requests. | Every stuck action and depleted pool must be represented. Each actual reason for blocking must be covered by the checked alternatives and peer stops. |

## Evidence about interrupt masks

There are two independent questions. Could an interrupt run while a
thread holds a lock? Must the thread reach a point that allows a wake?
An unknown mask requires counting the lock for preemption and supplies
no assurance that a wake is possible.

`MaskEvidence.covers_trace` proves that the two self-hosted exposure
sets together cover the same acquisitions as a single conservative
scan. `no_mask_assumption` excludes a handler requesting one of those
locks when the combined summary passes. These rules concern possible
exposure, including attempts that may succeed. They do not grant a
hardware guarantee to a declaration that claims a lock was masked.

The instruction model separately tracks a stack of saved masks.
`exposure_detected` covers every change from disabled to enabled.
`must_enabled` proves that a positive result from the block scan
implies interrupts are enabled at the end of the modeled sequence.
An erased instruction has no effect. An ordinary step in this model
assumes the operation preserves interrupt state.

For Rust, `path_sound` covers an arbitrary number of steps through a
graph of mask transitions. Joining different states loses certainty.
A callee may have enabled and then disabled interrupts. Only facts
about its exits apply after return. The proof uses a stable table and
assumes the return facts describe all normal paths. It does not prove
that the compiler computes these summaries correctly for every callee.

## Scope of the implementation claim

To compare the models with a separate Omega checkout containing the
corresponding compiler changes, supply the path explicitly.

```sh
python3 -B verify_soundness.py --synchronization /path/to/Omega
```

[projection.py](projection.py) reads selected source fragments. It translates
the comparisons and quantifiers of Rust’s `certifies_lock_edge` and the
bit operations of the compact self-hosted `unresolved` loop. It also checks the
signal completion, merge and wait-mask expressions from the Psi checker,
along with the acquisition, successful attempt, release, join and ownership
checks. It also translates the self-hosted publication verdict and the
overflow check for accumulating wire observation counts. It compares the
atomic read predicate, wire predicate, immediate packing, reader bitmap
updates, replay header and row comparisons, and publication rule with
their model functions. The comparisons also cover the lock mask updates,
edge insertion and both loops of the 16-bit order checker. The proof
checks the row augmentation separately from the loops that consume
the effective graph. It compares accumulation of exposed locks and
the interrupt mask intersection with the live source. The comparisons
also cover Rust mask initialization, joins and return classification,
the self-hosted instruction tests for possible and guaranteed interrupt
enable, and the two exposure sets. The translator checks that both
acquisition paths invoke the common update. The projections cover
the self-hosted ordering and equality of conditional holds and the Rust
test for keeping a hold after an exact store. They do not check the
entire merge implementation, provider alias rules or fixed-point driver. Lean proves
the recursive loop equalities by induction and checks the remaining
expressions by definitional equality.
For example, changing strict descent to a non-strict comparison breaks the
Rust equality. Replacing intersection with union in the bit filter breaks
the Omega equality. The translator refuses unfamiliar source shapes.
The comparison also runs negative controls in a temporary directory.
Each changes one expression and checks that Lean rejects the resulting
equality for the intended reason.

For saved Psi, `Wire.dispatched_live` proves that every offset in an
accepted nonempty span names a live one-based row. The same arithmetic
applies to block and operation spans. `Wire.collected_closed` proves that
the traversal starting from one entry includes all successors of every
processed block. `Wire.prefix_covered` applies this to every pending
call, task start and branch of a modeled execution. It does not require
the traversal to visit unreachable code.

`Wire.settled_stable` shows that a successful final sweep has checked
each collected row against the same final table. Exhausting the pass
limit without this result cannot admit the graph. `Wire.charge_exact`
proves that every successful addition preserves the mathematical count.
`Wire.worker_charged` accounts for the whole worker at a task start.
`Wire.budget_permuted` preserves the total even when pending actions
are arbitrarily reordered. Cancellation can remove pending work.
`Wire.no_unbounded_retry` therefore bounds reads across all modeled
interleavings. This permits conservative rejection of a finite loop.
The source comparison checks the span test and the three wire tags
that add machine entries. It assumes faithful translation of live rows
and the resolved edges, correct use of the queue and the absence of
extra actions introduced by the runtime or providers.

`Replay.local_evidence` and `Replay.published_protocol` cover local
checks as well as product replays. If any checked opcode is present
at publication, both paths require equality with the stored body. An
unbound local verdict is sufficient only in the absence of all modeled
operations. This includes a wait introduced after a plain body passed.
The reverse scan of the live array is modeled by a universal test on
the list of rows. An erased operation still needs the stored evidence.

`Replay.keeps_dependencies` proves that retaining all direct edges and
both interrupt masks also retains the edges inferred from preemption.
`Replay.published_dependency` proves strict descent in the current ranks
for every previously required edge, including an inferred edge. This
assumes the saved graph accurately records the original requirements.

`Replay.providers_exact` and `Replay.published_selection` connect
provider-aware sealing to a private replay. For a successful replay
publication the saved and checked selections must match. Comparing
the checked and live selections at sealing therefore also preserves the
original selection. The proof checks the entry, target, policy, runtime
settings, row count and every field of every live binding.
`Replay.live_selection` proves equality at each one-based slot in the
two inputs, irrespective of stale storage above the live count.
`Replay.sealed_selection` requires a successful body check, an exact
capture of the live table and successful provider-demand closure.
The source comparison covers snapshot creation, the row and header
comparisons, the call and task opcodes, the additional replay gate and
provider-aware sealing. It models the loops by descending lists and
assumes faithful storage operations, correct live slice indexing, that
a failure record is rejected and that the driver passes the current
table. An argument key represents the
compiler's stored value. This proof does not establish collision freedom,
provider implementation identity across environments, or conformance
of a provider to its progress contract.

`Entry.uniform` covers every finite sequence of accepted appends,
including attempts to mix entry-independent checks with a specific replay.
`Entry.same_append` reconciles the native binding flag with the Psi and
Wasm body counts. `Entry.psi_entry`, `Entry.native_entry` and
`Entry.wasm_entry` imply that the selected entry equals each nonzero
root used in the sequence. For Wasm this includes the function index
after imports, its main flag and the declared export. The comparison
checks six predicates in the three assembly paths. It assumes the caller
discards a failed product, reads the live table correctly, and preserves
identities through linking and execution. The live Psi root is absent
from the wire and this theorem does not authorize a decoded module.

The replay proof covers instruction rows, block boundaries, argument
rows and the modeled body header. The source comparison checks the header,
the three row tests and the final publication rule. It assumes correct construction,
indexing and iteration over the live slices. The proof does not establish
that the recorded fields capture every aspect of behavior. The observation
scan and bitmap theorems assume a complete execution trace and instruction
list.

The narrow source grammar, lookup and loop translations are trusted.
The compiler’s callers, construction of the conflict relation, code
generation and actual machine arithmetic are outside this comparison.
The default run without a checkout proves the model theorems only. The
compiler changes and regression tests live in the Omega repository.

A full language theorem still needs a preservation argument from every
accepted closed product to these rules or other sound rules. That includes
alias resolution, library summaries, dynamic dispatch, retries and atomics,
interrupts, task and provider behavior, and all exceptional paths. In
particular, the stop theorem assumes an accurate linear protocol for each
peer. The compiler still needs to justify that projection from real code.
A compiler proof must also cover optimization, saved Psi admission, and
the runtime implementation of each operation.
Unmodeled external events cannot be treated as enabled actions.
