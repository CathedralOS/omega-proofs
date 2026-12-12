# Ordinary hosted Psi admission

A source build can select providers that a saved image lacks. A successful
publication or an earlier launch cannot authorize a new installation.
After the [reporting census](PSISYNC-V6.2.md), the Rust runtime now checks
the final installation before invoking the guest. No command-line option,
retained file, observed trace or developer-supplied certificate is needed.

## Execution boundary

The check runs inside the common hosted invocation loop. It covers streaming,
retained and sliced execution, source and saved requests, case inputs and
prepared test images. The receiver checks the existing entry and provider
authorizations first. An authorized test selection can supply an entry for
an image with no default entry. Its free unit signature, artifact identity
and agreement with the installed machine are required. This changes only
the root used for the check. All bodies and global obligations are visited.

1. The host checks that the interpreter uses the closed module and compares
   all canonical semantic bytes with the request. Debug information plays
   no part in execution.
2. It visits the installed module and the actual provider choices. Any
   unsatisfied global obligation fails. The host computes a candidate set
   from the installed entry, then checks the entry, unique nonzero machine
   IDs, nonempty rows, existence of targets, closure and the
   [row policy](PSISYNC-V6.2.md#what-is-checked). A call to an uninstalled
   import is permitted only outside that closed set.
3. The checked owner consumes the instance. The loop can invoke and resume
   only this instance. It has no operation for replacing code or rebinding
   a provider. A fresh launch constructs a new owner.
4. The host can retain a diagnostic copy of the rows. A refusal may leave
   a published program on disk. Its presence is no evidence of admission.

The workload extension adds one fact to the prior policy. Tag 38 with
fact 6 requires a successfully bound built-in IEEE arithmetic adapter.
The host records the slot only after signature checking and binding.
An ambiguous slot fails. A name, a numeric-looking signature or a generic
foreign adapter cannot establish this fact. `numeric_refines` maps scalar
and aggregate replies to continued local execution, and a trap or rejection
to completion. The implementation contract excludes guest callbacks,
internal waits and parked numeric operations.

The hosted profile rejects atomics, actual suspensions, component providers,
indirect dispatch and unknown effects, including in dormant code. The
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

The [Lean source reader](PsiHostedAdmissionCheck.lean) checks all Rust
policy arms and the default refusal. Independent replay also checks the
installed rows against the published projection. When given both images,
it compares the entire supplied envelopes and checks the selected root.
It trusts whole-artifact inspection to extract the entry and rows.

## Trust ledger

The [v6 source register](PSISYNC-V6.md) still covers 3 restricted operations,
1 of 6 complete families and 8 trust groups. The hosted result covers part
of a second family. Count the following additional implementation contracts
separately when relying on that result.

| Boundary | Required property |
| --- | --- |
| Extraction and installation | The decoder, walker and binder supply the complete actual bodies, global obligations, implicit calls, selected entry and winning adapter identities. |
| Rust admission and toolchain | The compiled gate implements the checked decision and retains exclusive ownership across all hosted resumes. The supplied executable corresponds to the reviewed sources. |
| Interpreter and host | Concrete instructions, transfer and cleanup paths refine the projected steps. Numeric dispatch must return only the modeled outcomes. Bound descriptor I/O cannot wait for internal work or reenter the guest. Process exit stays in its isolated domain. |

The [review manifest](PSISYNC-HOST.sha256) flags changes to six Rust files
at the admission boundary. It is a review aid. It cannot verify the compiler
binary or detect omitted effects upstream. The source-to-executable
preservation proof and language-wide mandatory admission remain open.
No project axioms were added.

## Reproduce

Set OMEGA to the matching Omega tree and PSISYNC_OMEGA_BIN to its built
Rust compiler. Start with the [ordinary publication census](PSISYNC-V6.2.md#reproduce).
Choose new output directories.

```sh
python3 -B verify_soundness.py --synchronization "$OMEGA"
python3 -B verify_soundness.py --psi-corpus "$OMEGA" reports
python3 -B verify_soundness.py --psi-installations "$OMEGA" reports installations
```

The installation inventory verifies the source roster and report maps.
It requires ordinary positive and negative controls, then runs each
reported input with one unit of work, empty stdin and a read-only empty
guest directory on Linux x86-64. It attempts a saved launch whenever the
first request retained an image, even on refusal. It rejects a changed map,
a substituted image, an inconsistent entry or a failed independent check.
The direct probe compares the retained image with its snapshot. The runner
test also compares an independent publication and checks the complete
decoder output in an unrestricted run.

Each TSV keeps the first publication outcome and both launch results.
The JSON summary counts each first rejection once, in order of publication,
direct invocation and saved invocation. Separate percentages for direct,
saved and paired checks all use the entire input roster as denominator.
A missing provider on reload cannot obscure an earlier direct refusal.
A checked installation establishes neither application completion nor
source-level admission. Missing providers, pre-installation failures,
timeouts and absent reports never count as successful checks.
