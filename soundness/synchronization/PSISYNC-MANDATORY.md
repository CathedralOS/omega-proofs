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
| Self-host Wasm | The direct saved-Psi driver checks the image before emitting a closed Wasm32 freestanding module. | Stack lowering, module encoding and host correspondence |

All six families have an input admission rule. Only the restricted source
family has the complete v6 compiler theorem. An input check alone cannot
certify emitted machine code or guarantee that a supplier is available.

The scalar decoder constructs an executable input only after it checks
the same artifact's complete catalog. An incomplete scan, obligation in
any body or supplier slot returns an unsupported shape. A missing root returns its
own refusal with the fingerprint and no executable program. The direct, canonical and full native drivers consume
this shared result. No driver needs to remember to check a flag. This
also tightens scalar verification for non-executable consumers. General
artifact inspection remains separate.

The hosted default application build calls the direct driver and checks
the selected target, entry and program fingerprint before publishing.
General hosted builds remain incomplete. The direct driver allows up to
64 blocks per machine and 32 machines. The canonical bridge accepts up
to 16 entry blocks. The full native pipeline shares a 16-block budget
across machines. Lower-level stages that consume compiler data structures
still rely on the integrity of those structures and the compiler.
The Wasm path is a compiler library API.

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
missing, reentrant, activation or interrupt boundary used by a call or exit.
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
the identity and provider conclusions above. The proof covers a fixed
installation. A change of providers during a readiness pause requires
fresh admission in Rust. Transporting an existing stack across such a
change is a separate refinement obligation.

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
and exercises mismatched images and provider substitutions. With a compiler
argument it additionally checks fence refusal before ordinary publication,
run and retained run. It compares independent publication to direct and
saved execution of the launch-grant fixture and requires paired replay.
Without that argument it checks the source and models only.

Run the interpreter and saved-Psi compiler package controls from the Omega checkout.

```sh
"$OMEGA_BIN" run source/subsystems/interpreter/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/canonical_native_pipeline/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/full_native_pipeline/build.omg --tests
"$OMEGA_BIN" run source/subsystems/compiler/psi-to-native/driver/saved_psi_to_native/build.omg --tests
```

The [older split review](PSISYNC-HOST-SPLIT.md) remains reproducible at
its pinned revision. Its ordinary fallback and workload counts are historical.

The 71 source pins correspond to Omega `2574a18621a`. The Linux x86-64
test compiler was built at `3ae790574a6` before integrating the next
upstream native driver. All six interpreter tests passed at that revision,
including exhaustion and resumption at an operation and a selected edge.
With the same compiler, the full native pipeline and standalone verifier
passed all eight tests on the pinned sources. The refusal checks include
a missing root, invalid target, corrupt bytes and undersized destination.

The direct driver tests cover the six supported native target profiles,
a byte-for-byte comparison of the 48-byte Wasm module, and refusal of
a blocking declaration in an uncalled machine. The Wasm test also
requires an unchanged destination on short output and unsupported
saturating arithmetic. The tests exercise the producers. They do not
prove refinement of the physical targets.

## Measured installations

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
