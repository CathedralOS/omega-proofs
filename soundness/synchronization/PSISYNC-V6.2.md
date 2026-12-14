# Ordinary Psi dispatch and workload coverage

> This document describes the earlier host. For Omega `e2211d315f2`
> see [ordinary and strict entry points](PSISYNC-HOST-SPLIT.md).
> Ordinary execution can now return an empty, uncertified dispatch.

An ordinary Psi artifact describes boundary calls. Only installation decides
whether they invoke a local provider, a component or the host. A declaration
that a machine may block does not identify which case occurs. This is why
the [publication report](PSISYNC-V6.1.md) alone cannot settle the runner's
32 obligations.

## Status

The Rust interpreter now projects the actual installation **before its first
instruction**. The full output of `omega run --keep` includes this projection
in `psi.dispatch` alongside the retained `program.oterm`. The checker reads
the projection of that image and the installation. It never reads a guest
event log. The installation is computed for the ordinary host run even
when the user does not request retained files.

These publication measurements preceded enforcement. A report has no
authority to launch code. [Hosted admission](PSISYNC-HOST.md) now checks
the actual installation at the Rust runtime boundary. The existing
[v6 compiler](PSISYNC-V6.md) still requires admission, generation and
source identity at load.

## What is checked

[PsiSerialDispatch](PsiSerialDispatch.lean) checks the ordered publication
tags against every installed row, including rows in dormant machines.
A neutral map uses the same serial semantics with no separate origin
evidence. An empty or inconsistent map fails. The installation additionally
identifies the entry, the first zero-based row of each body and outgoing
calls. Body intervals must partition the projection. IDs must be nonzero
and unique. Targets must exist. Direct calls, no-normal transfers, owned
cleanups and installed local provider calls contribute edges.

| Tag | Fact | Meaning |
| ---: | ---: | --- |
| 0 | 0 | Ordinary local computation |
| 121 | 1 | May-block declaration only |
| 71–75 | 9 | Typed and legally ordered atomic access with a runtime local backing check |
| 111 | 10 | Local catalog call, with every descriptor target and its callees checked when the caller is live |
| 38 | 2 | Call to a selected local provider |
| 38 | 3 | Completion routed to a local provider |
| 38 | 4 | Bound descriptor adapter |
| 38 | 5 | Process exit bound to the isolated domain |
| 38 | 6 | Bound built-in arithmetic adapter |
| 38 | 8 | Bound clock poll with descriptor-free, finite delays only |
| 38 | 253 | Uninstalled import in a provably unreachable body only |

Every other combination fails even in a dormant body. In particular, a
suspension crossing, a must-block promise, a callback or an indirect call
cannot be justified by a may-block declaration. Component installations
are outside this profile. Host selection follows the adapter that actually
bound the slot after ABI checks. Exit resolution uses the primitive's
public requirement and the interpreter's completion resolution.

The checker proposes a live set and verifies closure from the entry.
`included` proves that all machines reachable by any number of calls are
inside the set. `exclusion` proves that the only unresolved row allowed is
an uninstalled import outside every such path. A newly added edge to such
a helper causes rejection. The serial model overapproximates control flow
by permitting any active row at every running step. The sponsor may pause
or resume and the host may wait forever. `graph_safe` excludes internal
blocking and reentry for every reachable state in this model. There is no
termination, fairness or external progress claim.

## Self-host correspondence

The compiler and saved wire formats use different tag spaces. The
[Lean reader](PsiSelfProjectionCheck.lean) parses the classifier bodies in
`source/subsystems/compiler/psi/sync-executable/report.omg`. It interprets
ordered ranges, equality, alternatives, the atomic event selector and the
unknown fallback. It checks all 256 input tags, all 65,536 saved opcode and
selector combinations and all 256 terminator tags against the independent
[review table](PsiSelfProjection.lean). A grammar change requires review.

`agrees` proves equality on every input after this check. `detects` proves
that all 21 reviewed compiler synchronization tags retain their identities.
`no_omission` and `neutral_safe` connect the full list of classified inputs
to the shared absence proof. The self-host producer now also observes the
final terminator of each emitted and decoded block. Process exit has tag
58 in the compiler and tag 17 in the saved terminator namespace. Both
produce obligation 38. The four-operation saved worker has five rows,
including the neutral return. Its wire bytes are unchanged.

A direct call in compiler Psi (13) can be routed to the host after
installation. Both saved result conventions (33 and 34) therefore
produce obligation 38, as do boundary calls (35) and stream calls (185).
This is a conservative classification even for calls that later resolve
locally. `project_call` proves the correspondence. The interpreter reads
the live row again before dispatch. A candidate lacking obligation 38
faults before any build request, service or native provider handoff.
`handoff_row` excludes such a handoff from any map that passed the shared
absence check. The source reader checks the four constants and the full
`maybe_host` decision. The provider implementations remain separate
obligations.

### Self-host translation check

Before returning a newly appended machine, the ordinary Psi publisher
compares the entire checked instruction tape to the new operation suffix.
The check includes erased slots, unreferenced spans and instructions after
an early exit. Every tracked source row must be live. Every emitted row
must have a known classification. The two ordered sequences of tracked
effects must agree, including destination and operand identities. A
mismatch invalidates the module. Neither a valid progress snapshot nor
a matching count is sufficient.

The [publication proof](PsiPublishedEffects.lean) proves this sequence
property and preservation of absence in both directions for the 21-tag
inventory and direct calls. The comparison uses 13 internally to keep
direct calls distinct from terminators and stream calls. An inserted
bound call fails. Both direct call result conventions must agree with
the destination. The comparison checks the callee, arity and every
argument value ID using the two live arenas. `read_exact` proves the
bounds and element correspondence for successful reads, including a
zero-length call that never reads an offset. A regression exercises a
lost call after an exit even with a fresh progress snapshot. It compares the two values of a relocated compare-and-exchange
argument pair, distinguishes a prior-value result from a Boolean result
and checks order fields in their respective layouts. Task control accepts
only the exact immediates 1 and 2. Activation uses the full selector byte.
The reader checks the gate's source and its position in the publisher.
A regression puts a fence after process exit and verifies refusal even
when the progress snapshot is fresh.

[Service publication](PsiServiceLink.lean) checks each direct call,
stream operation and process exit against the block table. Each must have
exactly one owner. Nonempty spans must stay within the live instruction
table. A live exit ends publication of that block, including when more
source statements follow. The separate whole-tape comparison still
rejects any lost direct call or tracked synchronization operation.

For each visited service instruction the publisher checks the following.

- A call must emit exactly one call. The slot is the explicit contract,
  or the target in the absence of one, when the selected declaration is a
  boundary operation. Otherwise the slot is zero. An explicit contract
  outside the declaration table fails.
- A stream operation must retain its destination, both operands and
  selector. Selectors 1 through 23 include byte and line input. Selector 6 adds bit
  16 for a single-byte write according to the checked operand type. A
  source selector cannot supply this bit. Erased stream operations fail.
- A process exit must produce the exit terminator with the same status
  and no extra operation. A proof-only exit may be skipped immediately
  before a final, non-erased unreachable instruction in the same block.

Fresh operations have no preinstalled build or native provider. The
portable decoder also clears those indices. The Lean source reader
checks the service constants and reviewed publication and decoding
fragments. These results still rely on extraction of the live tables
and execution of the reviewed Omega code. They do not cover earlier
lowering, general control flow, memory visibility, alias identity,
subsequent host selection or the behavior of a selected provider.

## Mandatory exclusions in ordinary self-host execution

The ordinary native and Wasm gates inspect every compiler instruction,
including erased rows, task immediates and activation selectors. Raw
Psi launch and resume repeat the inspection for the live operation
and terminator arrays. A cached summary cannot override either check.

When any slot can observe an atomic value, launch and resume also
recompute the progress graph. Every frame, including every pending
caller, must name a nonzero machine and a block assigned to that machine
by the graph. Launch resets the stack before the check. `frames_live`
and `resume_bounded` in [the source reader](PsiGuardSource.lean) prove
these conditions are necessary on resume. The graph builder, fixed-point
solver and preservation of state across host handoffs remain obligations.

The public single-instruction evaluator has no control-flow witness.
It requires zero from the saved classifier for the selected tag and
immediate, even when the entire module passes the vocabulary check.
`leaf_safe` composes this test with the absence rule for any nonempty
set of allowed selections in the serial model. The private evaluator
used inside the checked loop retains its ordinary atomic behavior.

| Category | Remaining obligation after the shared screen |
| --- | --- |
| 0 | Complete extraction and preservation of local behavior |
| 38 | Provider, I/O or exit contract |
| 71–76 | Atomic semantics and observation bounds |
| 121–126 | Progress, activation and ownership |
| 135 | Compiler carrier growth semantics |
| Other | Refusal, with the single saved instruction exception below |

The [target proof](PsiCompilerTargets.lean) characterizes the full set
with `routed_exact`. The `target_routed` and `wire_routed` results apply to
each slot on an accepted path. Indirect calls, IRQ operations, callbacks,
foreign calls and explicit worker operations cannot pass merely because
they have a known classification. The prior worker and unknown-tag
exclusions remain proved. [GuardSource](PsiGuardSource.lean) checks the
new scans and projects the original v3 clauses. The v6 target reader
and its digest changed. The certified source grammar and kernel did not.

The interpreter treats saved opcode 126 as an immediate success.
`hardware_exact` proves that only this opcode can pass with report
category 141. In particular, saved port writes fail even in a dormant
body. The [reader](PsiSelfProjectionCheck.lean) checks the evaluator's
literal transition arm, rejecting a changed result, a substituted
operation or a duplicate arm. The original report still records 141.
This concerns the saved interpreter only. It proves no hardware fence,
DMA or native assembly semantics.

The screen delegates the remaining categories to existing checks.
Recognition and exclusion do not establish that the delegated checks
are sufficient. These paths receive no new end-to-end v6 credit.

## Workload inventory

The [per-entry results](PSISYNC-V6.2-workloads.tsv) cover all 387 program
samples and four applications at [Omega e08c870](https://github.com/CathedralOS/Omega/commit/e08c870fb85f13e3664823c70171e6921ef5eada),
before the additional exclusions above. The same Linux x86-64 Rust
compiler published and reopened the samples. Lean checked all 293 returned
maps. An outcome is the first nonzero row in publication order or the
stage that failed. The last column records separate, strict v6 source
admission.

| First outcome for a program sample | Count |
| --- | ---: |
| Possible suspension or blocking (121) | 241 |
| Compilation error | 92 |
| Boundary call (38) | 32 |
| No projected effects | 15 |
| Unknown or incomplete entry (255) | 5 |
| Saved inspection error | 2 |

Of 278 non-neutral maps, 239 use exactly tags 38 and 121, 26 use only
38 and two use only 121. Resolving provider choices and distinguishing
declarations from actual suspension is relevant to 267 samples. This
is an upper bound on the number that extension could admit. Five more
maps need indirect calls, five have tag 255, and one also needs atomic
operations. These last groups are disjoint when tag 255 takes precedence.

All 15 neutral samples passed the serial dispatch checker for direct and
saved launches. For each pair the retained images and dispatch files were
byte-identical. The one-unit work limit probes installation only. The
92 compile failures include negative controls. Two published images,
`collections/inventory_lookup` and `text/masked_byte_scan`, failed
semantic inspection. Neither failure establishes a synchronization error.

For this snapshot, samples used 90 or 120 seconds per stage. A separate
355-second compile limit and 155-second inspection limit resolved
`algorithms/dutch_flag`. The retry of `games/dungeon_crawler_cli` also
completed. The default run below can therefore report more timeouts.

## Runner measurement

The Linux x86-64 application `source/application/psi-sync-runner/build.omg`
produced 6,093 rows across 243 bodies. Of 499 call edges, the closure
algorithm considered edges from the 151 machines it reached. All 32
nonzero rows were accounted for.

| Classification | Rows |
| --- | ---: |
| May-block declarations | 14 |
| Local provider calls | 3 |
| Local completion calls | 9 |
| Bound descriptor calls | 2 |
| Isolated exit | 1 |
| Unbound calls in two unreachable helpers | 3 |

The full image and pre-invocation file were byte-identical across EOF
(exit status 1) and the zero selector followed by `examples/saved.psiterm`
(exit status 0 with the expected 20-byte decoder reply). A separate
ordinary build emitted the same 2,472,158 bytes. Both the fresh and
reloaded maps passed the Lean dispatch check against the installation. The older
6,056-row measurement predates the terminator accounting change in the
interpreter linked into the runner.

## Compiler request products

Ordinary OCREQ publication now reopens the actual product bytes with
the self-host decoder before returning success. The request supports
one parameterless entry and one block. A unit product has just a
return-unit terminator. A byte product must define the expected unsigned
byte with one constant and return that value. Both require the complete
neutral report, with one or two rows respectively. Decode failure, extra
instructions, unknown effects, substituted values, unsupported suspension
flags and trailing bytes prevent publication. Check-only requests do
not produce an executable.

[The product proof](PsiRequestProduct.lean) derives the shared
`Compatibility.check` predicate from the reviewed classifier, decoded
shape and summary. It excludes suspension and applies serial safety
to all modeled executions. [The reader](PsiRequestProductCheck.lean)
checks the two final emission gates and the copy and admission
expressions. The self-host source reader also inspects the saved integer
decoder and its suspension guard. The result relies on correct decoding
of the complete operation list, summary construction, the implementation
of the source expressions and unchanged transfer to the consumer.
It does not verify request parsing, source lowering or native code.

The comparison suite builds a separate test package with the application's
unchanged emitter and the ordinary decoder and interpreter. Both engines
must round-trip 42 and unit and refuse altered product shapes. This keeps
the interpreter execution test's providers outside the application. The
application itself uses the decoder. Its native and interpreted runs on
a sealed byte request for `40 + 2` emitted identical 151-byte products.
These are raw self-host PSITERM programs. Rust's saved PSIART entry
still requires its own envelope and host authorization.

## Application installations

The independent publication and launch checks for Omega `17ffc9d1232`
gave the following results on Linux x86-64. Every direct installation
matched a separate image and passed the hosted checker. None obtained
the required providers on standalone saved reload.

| Application | Image bytes | Machines | Rows | Nonzero rows |
| --- | ---: | ---: | ---: | ---: |
| construction | 66,850,162 | 735 | 129,889 | 166 |
| ocreq | 23,286,650 | 992 | 38,933 | 122 |
| psi-sync-runner | 2,480,074 | 243 | 6,142 | 32 |

The table below records the earlier breakdown on `7942a508d86`.
Two neutral rows were added to both applications that include the
self-host decoder. The ordered nonzero tags and boundary slots remained
identical in all three applications.

| Application | Rows | May-block | Local calls | Local completions | Descriptor | Exit | Dormant imports |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| psi-sync-runner | 6,140 | 14 | 3 | 9 | 2 | 1 | 3 |
| ocreq | 38,931 | 69 | 5 | 3 | 2 | 1 | 42 |
| construction | 129,889 | 102 | 7 | 10 | 2 | 1 | 44 |

All three direct installations passed the serial projection check on
bytes identical to their independent publication. The corpus probe
uses `omega run --keep --psi-work-budget 1 --target linux_x86_64` with
the application's build.omg. The runner and ocreq additionally completed
full runs. The ocreq decoder added 4,701 local rows and left its 122
obligations unchanged.
The standalone saved launches of **all three** images refused the
unbound console read and write requirements before installation. Reading
the saved map succeeds. It cannot replace the provider bindings selected
by the build. No ordinary application received strict certification.

The fourth application, the compiler itself, failed to allocate memory
during contract checking of 19,100 machines. The build had a 12,500,000
KiB address-space limit and a 1,550-second timeout. It produced no image.
Its `compile-error` entry records an infrastructure limit. The effect
count remains unknown.

There is a concrete reason to require executable identity. Rebuilding
the runner at [Omega b32bdfa](https://github.com/CathedralOS/Omega/commit/b32bdfa369c6d0382df8f8c527e61f37fad1250c)
produced a different image of exactly the same size. Both the complete
6,093-row projection and the installation file were byte-identical
between revisions. The SHA-256 prefixes of these two measured images
were `2a5eab453245dca3` and `ee966cf7603d64d5`. Each image matched its
own independent build. A cached decision keyed by either report alone
could be reused across distinct executables.

## Reproduce

Use a paired Rust Omega binary on Linux x86-64. Run from the proof tree.

```sh
export OMEGA=/path/to/Omega
export PSISYNC_OMEGA_BIN=/path/to/omega
python3 -B verify_soundness.py --synchronization "$OMEGA"
python3 -B verify_soundness.py --psi-corpus "$OMEGA" NEW_DIRECTORY
```

The first command includes fresh and saved execution controls and the
real runner when PSISYNC_OMEGA_BIN is supplied. The second measures every
program and application main file. It builds a sibling build.omg when
available and inspects the resulting artifact without running the guest.
PSISYNC_PUBLISHER can specify a different compatible publisher. Each
compilation and each inspection has a separate time limit of 90 seconds
for samples and 440 seconds for applications. Two sample jobs or one
application job run at a time. The JSONL files retain raw results.
The `images` subtree keeps every independently published executable
that produced a report. The [installation census](PSISYNC-HOST.md#reproduce)
requires these bytes and compares both the direct and saved launches
to them. Use the same checkout for both steps since package identities
can change across paths. The
grouped JSON files report the first obligation and the entire set of
nonzero tags. The coverage.json summary separates the reviewed v6 source
count from the number of neutral maps and groups exact tag combinations.
The workloads.tsv inventory contains one record per input.
Compilation errors, inspection errors and timeouts stay in
the denominator and never count as absence.

For one retained run, set RUN to the directory printed by `omega run --keep`.

```sh
"$PSISYNC_OMEGA_BIN" psi inspect --artifact "$RUN/program.oterm" > "$RUN/inspection.txt"
python3 -B verify_soundness.py --psi-dispatch "$RUN/inspection.txt" "$RUN/psi.dispatch"
```

## Trust and remaining work

The v6 register remains at three restricted operations, one mandatory
family and eight trust groups. Classifier detection covers 21 of 21
reviewed tags. That figure measures detection only. No ordinary family
is promoted by these diagnostics.

The reporting path relies on the following additional implementation
boundaries. None is a new Lean axiom.

- Rust extraction must cover the executed instructions, implicit calls,
  global state, provider selections and the complete call graph. Lean
  checks closure of the supplied graph. It cannot reconstruct missing edges
  from tag bytes alone.
- Interpreter actions must refine the classified effects. The environment
  permits descriptor I/O to return, terminate or wait externally. It must
  never depend on internal work or reenter the guest.
- The Omega lexer, interpretation of the classifier fragment, complete
  row emission and the correspondence of atomic event fields to actual
  effects require trust. Self-host summaries alone cannot establish that
  a complete list reached the checker.
- A retained file can be replaced. Two executables can have the same
  tag map. The host now checks the exact semantic bytes and
  installation on each launch. Offline projection replay alone has no
  equivalent authority.

Native and Wasm lowering, raw Rust embedding, general self-host execution
and source-to-executable preservation remain outside this result.
