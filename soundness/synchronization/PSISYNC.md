# Deadlock freedom for closed Psi workers

The kernel executes the same transition functions Lean checks. It accepts
PSISYNC v1 from either evidence producer and a restricted self-host PSITERM
image. Both require an independent reference and 15 rank bytes. No trace,
observer, compiler verdict or successful run appears in the safety premise.

## Run the kernel

From the proof repository on Linux x86-64 with the pinned Lean toolchain,
build the standalone host into a new file. It checks inputs before taking
any guest step. A format error is final.

```sh
build=$(mktemp -d)
python3 -B verify_soundness.py --psi-build "$build/omega-psi-kernel"
ex=soundness/synchronization/examples
"$build/omega-psi-kernel" psisync "$ex/two-workers.sync" "$ex/two-workers.psisync" "$ex/two-workers.ranks"
"$build/omega-psi-kernel" psiterm "$ex/saved.sync" "$ex/saved.psiterm" "$ex/saved.ranks"
```

[PsiKernel](PsiKernel.lean) is the entire standalone I/O wrapper. The build
checks axiom reports, compiles the checked modules, tests both formats
and their rejection paths, then publishes the host. This compiles the
interpreter itself. Guest native translation and linking are separate work.

For the interpreted checks, use the following commands.

```sh
python3 -B verify_soundness.py --psi-sync
python3 -B verify_soundness.py --psi-sync "$ex/two-workers.sync" "$ex/two-workers.psisync" "$ex/two-workers.ranks"
python3 -B verify_soundness.py --psi-saved "$ex/saved.sync" "$ex/saved.psiterm" "$ex/saved.ranks" --kernel
```

Omit `--kernel` to validate saved bytes only. To publish a single nonempty
compact worker from either producer, use
`--psi-publish REFERENCE PSISYNC RANKS NEW-PSITERM`. The output path must
be new. [PsiPublish](PsiPublish.lean) proves both encodings contain the
same worker and satisfy admission.

## The universal result

[PsiAdmission](PsiAdmission.lean) keeps the original theorem.

```lean
theorem omega_deadlock_free (p : Executable) (h : admitted p) :
    ∀ s, Reachable p s → ¬ InternalDeadlock s
```

[PsiCore](PsiCore.lean) starts all workers with empty hands and no signals.
Any enabled worker may step. An internally deadlocked group is nonempty.
Every member is unfinished and disabled, and every lock a member awaits
is held within the group. Unrelated running threads cannot conceal a blocked
subset. [Workers](Workers.lean) checks ownership, strict rank descent,
prior publication and empty return. [PsiRefinement](PsiRefinement.lean)
relates concrete steps and refusals to that model. [PsiRuntime](PsiRuntime.lean)
proves the first-enabled driver completes and that **no infinite sequence
of advancing steps** exists in any worker order. This is independent of
fairness. The host could still suspend a process indefinitely.

For ordinary saved images, [PsiDispatch](PsiDispatch.lean) proves
`omega_production_deadlock_free` from **only**
`validateBytes source image ranks = some row`. The result includes
successful execution through the internal decoder, an exact criterion for
accepting any decoder proposal, and a universal statement about every
reachable program counter and pair of tables. At each state there is a
corresponding reachable abstract state free of internal deadlock. The next
step advances or returns. Execution from that point completes within the
remaining number of operations. No infinite chain of advances exists.

| Obligation | Machine-checked evidence |
| --- | --- |
| Artifact identity | [PsiSaved](PsiSaved.lean) checks the entire encoding against the independent reference. [PsiFetch](PsiFetch.lean) proves fetching opcodes and operands from those bytes yields precisely the compact program. |
| No omitted effects | [PsiImage](PsiImage.lean) proves round-trip decoding. `dispatch_exact` equates the rows actually dispatched with the validated image and the full proposed program. |
| Step correspondence | [PsiMachine](PsiMachine.lean) proves `advance_exact`. Every advance increments the program counter by one and corresponds to an abstract step from the same related state. `machine_refusal` reflects blocked states, including a stranded unit return. |
| Mandatory admission | `mandatory_admission` proves every successful saved launch came through byte validation and certification. `external_exact` quantifies over arbitrary decoder outputs and exit statuses. For compact input, [PsiBoundary](PsiBoundary.lean) proves `omega_compact_deadlock_free` from pre-execution admission, including completion of the driver and every maximal schedule. |
| Capacity | [PsiLimits](PsiLimits.lean) proves the saved size is exactly `94 + 36n` bytes and the single-worker compact size is `10 + 2(n + 1)`. The 2,362-byte and 138-byte limits are each equivalent to at most 63 effects. All well-formed compact images fit in 2,073 bytes. |

## Optional self-host decoder

Set `OMEGA` to the companion Omega checkout. Run the decoder comparison
from the proof repository.

```sh
decoder=$(mktemp -d)
(cd "$OMEGA" && omega --no-opt --target linux_x86_64 --build-dir "$decoder" source/application/psi-sync-runner/build.omg)
python3 -B verify_soundness.py --psi-sync --interpreter "$decoder/omega-program"
python3 -B verify_soundness.py --psi-saved "$ex/saved.sync" "$ex/saved.psiterm" "$ex/saved.ranks" "$decoder/omega-program"
```

The Omega adapter calls the ordinary decoder and submits the complete
PSISYNC worker **before execution**. Its transport adds a leading zero
to the original PSITERM bytes so an old observer rejects the request.
Neither artifact format changes. [PsiSavedRun](PsiSavedRun.lean) checks the
original buffer before invoking the adapter. It bounds the reply, requires
a successful exit, and compares every byte to the independently proved
fetch. Only the verified kernel executes the decoded row. A different
safe worker also fails. The standalone host has no adapter dependency.

The general Omega interpreter refuses these synchronization modules at
entry, stepping and resumption. Its independent implementation of the four
synchronization operations was removed. Parity tests cover bypass attempts.
The proof covers the kernel, including admission of any proposed bytes.
It does not prove the Omega source, its compiler or all unrelated launchers
implement those guards correctly.

## Frozen formats and scope

Each reference line is one worker. Use single spaces, LF line breaks and a
final `return`. The other tokens are `acquire:N`, `release:N`, `complete:N`
and `wait:N`. Lock and signal IDs separately range from 1 to 15. An earlier
publication by the same worker must justify each wait. Byte `i - 1` of
the certificate ranks lock `i`. A newly acquired lock must rank strictly
below all current holds. The [two workers](examples/two-workers.sync)
contend for lock 2, with ranks 2 and 1 for locks 1 and 2.

* PSISYNC starts with ASCII `PSISYNC`, version 1 and 1–16 workers. Each
  has 1–64 pairs including unit return (6, 0). Opcodes 170–173 denote the
  four effects in the order above. Each takes one nonzero ID byte.
* PSITERM format 321, vocabulary 144 admits one nonempty worker, entry 1,
  one unit machine, one block, no parameters, effects 188–191 and a unit
  return. The validator checks headers, all fields, empty tables and EOF.
  The [example](examples/saved.sync) has four operations and 238 bytes.
* Callback (174), interrupt use (175) and try-lock (176) need reentry,
  preemption and conditional ownership semantics respectively. Admission
  rejects them along with resets, masked acquisition, branches, tasks,
  atomics and providers. The capacity proof justifies the fixed bound.
  It gives no unbounded-program guarantee.

## Trusted assumptions and coverage

1. The Lean kernel and definitions specify the intended computation.
   There are no project axioms or assumed simulations. The build checks
   dependencies against `propext`, `Classical.choice` and `Quot.sound`.
2. Running the standalone host trusts the pinned Lean compiler, C toolchain,
   linker, runtime, machine and OS to execute the checked definitions
   faithfully. Interpreted execution trusts the Lean evaluator and runtime.
   Host scheduling, memory availability, file I/O and reporting are outside
   the guest model. Inputs are read before size checks.
3. Host I/O must supply the intended immutable file contents. The optional
   decoder runs as a separate process. Its isolation and availability are
   host obligations. No decoder correctness assumption grants admission.
   Supply a reference independent of compiler output for any claim about
   source intent. The proof starts at the executable bytes.
4. The two producers share the checker. General Rust portable execution,
   the general Omega interpreter outside this profile, both guest native
   routes and both Wasm routes remain outside this guarantee. The Rust
   coverage test decodes seven current fixtures and rejects historical
   marker 289. Four require provider boundaries, one calls a helper, one
   retains an extra declaration and one uses scalar control flow. **0/8**
   qualify for saved admission. The admitted examples are synthetic and
   do not estimate real application coverage.
