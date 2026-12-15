# Mandatory synchronization admission

A program could previously run after its installation failed serial
admission. The ordinary Rust host now refuses the launch. The historical
strict names refer to the same functions. A report, an earlier invocation,
producer trust or a selected test cannot authorize another launch.

## What is enforced

| Execution family | Admission boundary | Remaining obligation |
| --- | --- | --- |
| v6 source executable | Existing checked compiler and loader | Restricted grammar and host contracts |
| Rust interpreter | Check the whole module on publication and raw entry. Hosted launches also check the exact installation before the first quantum. | Rust correspondence, external adapter contracts and source extraction |
| Rust native including Wasm output | Check the retained root and components before lowering and reuse. Check compiler builtins during provider admission. | Final code, linking, foreign providers, deployment and hardware |
| Self-host Psi | Both source and saved execution check the decoded image, zero obligations, local calls and supported instructions before entering private execution. | Decoder completeness and interpreter refinement |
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

The hosted default application build calls the direct driver and checks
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
source and saved execution. Both
implementations retain separate synthetic instruction tests.

The Rust implementation recomputes the decision in process. Lean
independently checks the finite decision rules and replays retained
installations. The [source pins](PSISYNC-MANDATORY.sha256) detect changes
to reviewed sources. They cannot establish that a supplied binary was built
from those sources. The Rust and Omega decoders, lowering, correspondence
of the reviewed code to the model, host implementations, toolchains,
loader and deployment remain trusted. Embedded instances require a bound
adapter contract. The raw resumable API cannot replace such a binding
with an arbitrary handler at each quantum.

## Reproduce

From the proofs repository, use the matching Omega checkout and its freshly
built compiler. Set OMEGA_LIBRARY_ROOT to its source/library directory.

```sh
python3 verify_soundness.py --synchronization
python3 verify_soundness.py --psi-mandatory "$OMEGA" "$OMEGA_BIN"
```

The second command checks the pins, mutates admission and invocation rules,
and exercises mismatched images and provider substitutions. It reads
the driver test's 48-byte expected module and independently validates
it against the expression `19 + 23`. Every single-bit change must fail.
Run the driver test separately to compare the writer to that vector.
With a compiler argument it additionally checks fence refusal before ordinary publication,
run and retained run. It compares independent publication to direct and
saved execution of the launch-grant fixture and requires paired replay.
Without that argument it checks the source and models only.

To qualify one workload, supply its path relative to the Omega checkout.

```sh
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" samples/programs/basics/standalone/main.omg
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" samples/programs/algorithms/dijkstra_binary_heap/main.omg
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" source/application/construction/main.omg
```

The workload check uses a sibling `build.omg` when present. It requires
independent publication, direct capture and saved capture of the exact
same bytes. Lean must accept both installations and their provider graphs
must agree. A launch missing its provider fails this check. An application
can pass direct admission while failing paired qualification. The
one-unit work budget measures admission only.

Run the interpreter and saved-Psi compiler package controls from the Omega checkout.

```sh
"$OMEGA_BIN" run source/subsystems/interpreter/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/full_native_pipeline/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/targets/wasm/build.omg --tests
```

The [older split review](PSISYNC-HOST-SPLIT.md) remains reproducible at
its pinned revision. Its ordinary fallback and workload counts are historical.

The 79 source pins correspond to merged Omega `4dc3f43da599`.
The scalar reader may narrow the call graph for a target contract.
It still screens the entire module catalog before returning a program.
Both standalone publication and the saved-output drivers consume this
checked result. The shared output proof is independent of the size
of the artifact buffer. The general Wasm rejection test republishes a previously successful input with a
blocking contract and checks that module, component and WIT outputs
are untouched on refusal.

The direct driver tests cover the six supported native target profiles,
a byte-for-byte comparison of the 48-byte Wasm module, and refusal of
a blocking declaration in an uncalled machine. The Wasm test also
requires an unchanged destination on short output and unsupported
saturating arithmetic. The tests exercise the producers. They do not
prove refinement of the physical targets.

## Measured installations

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
