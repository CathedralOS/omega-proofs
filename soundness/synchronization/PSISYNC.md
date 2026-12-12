# Deadlock freedom for closed Psi workers

Both compilers can supply PSISYNC v1 evidence for a closed interpreter.
One nonempty worker can also run through the ordinary self-host PSITERM
decoder and step function. Both paths check the same independent reference
and ranks. The production run additionally checks an observation after
every operation. A producer's success never grants admission.

## Run the boundary

Use the repository's pinned Lean from the repository root. The first
command builds the Lean modules in a fresh directory, checks axiom
reports, runs an example and exercises the rejection paths. The second
runs a single program. It exits successfully only after all workers finish.

```sh
python3 -B verify_soundness.py --psi-sync
ex=soundness/synchronization/examples/two-workers
python3 -B verify_soundness.py --psi-sync "$ex.sync" "$ex.psisync" "$ex.ranks"
```

The [example](examples/two-workers.sync) has two workers contending for
lock 2. Worker one can acquire lock 2 while holding lock 1. The proposed
rank of 1 is 2 and the rank of 2 is 1. Reversing the ranks fails admission.
Omitting a worker from the binary also fails even if the remainder is safe.

Each reference line is one worker. Use single spaces, LF line breaks and a
final `return` on every line. The other tokens are `acquire:N`, `release:N`,
`complete:N` and `wait:N`. Lock and signal IDs each range from 1 to 15.
Obtain the reference independently of the translation being checked.
If both inputs come from a faulty front end, the theorem still covers the
executed program, but correspondence to the intended source is open.

## Ordinary saved Psi on Linux x86-64

Set `OMEGA` to the companion Omega checkout. From the proofs repository
build the observer, run the integration suite and execute the saved example.

```sh
build=$(mktemp -d)
(cd "$OMEGA" && omega --no-opt --target linux_x86_64 --build-dir "$build" source/application/psi-sync-runner/build.omg)
runner="$build/omega-program"
python3 -B verify_soundness.py --psi-sync --interpreter "$runner"
ex=soundness/synchronization/examples/saved
python3 -B verify_soundness.py --psi-saved "$ex.sync" "$ex.psiterm" "$ex.ranks" "$runner"
```

Omit the runner to check bytes only. To publish a one-worker PSISYNC
file from either compiler, use a fresh output path and run the saved
validator on the result. Publication checks that the complete original
executable, independent reference and saved module all agree.

```sh
python3 -B verify_soundness.py --psi-publish "$ref" "$compact" "$ranks" "$build/new.psiterm"
python3 -B verify_soundness.py --psi-saved "$ref" "$build/new.psiterm" "$ranks" "$runner"
```

The ordinary self-host publisher can also emit this format directly.
The shared 238-byte example contains entry 1, one block, no parameters,
four effect rows and a unit return. The verifier admits 1–63 operations
in this shape. Format 321 and vocabulary 144 assign 188–191 to acquire,
release, complete and wait. Each 36-byte operation includes its sequential
ID, header, tag, resource and reserved fields. The validator compares the
entire image including the header, empty tables, return and end of file.

[PsiSavedRun](PsiSavedRun.lean) reads the input once. After validation it
pipes that same buffer to the selected executable. The observer uses
`decode_psi_module`, `psi_exec_init_host` and `psi_exec_step_or_host`.
It checks the frame and program counter and reports the initial lock
and signal tables, then each decoded tag and operand and the next tables.
The verifier requires a successful unit return and exact byte equality
with the expected trace. A failed run or mismatch cannot yield success.
The integration suite exercises both four and 63 operations.

## Proof boundary

[PsiAdmission.lean](PsiAdmission.lean) states the central theorem.

```lean
theorem omega_deadlock_free (p : Executable) (h : admitted p) :
    ∀ s, Reachable p s → ¬ InternalDeadlock s
```

Reachability starts with empty hands and no signals. Any enabled worker
may step. A nonempty group is internally deadlocked if each member is
unfinished, has no enabled step, and any lock it awaits is held inside
the group. This includes invalid releases, stranded returns and unready
signal waits. Unrelated running workers cannot hide a blocked subset.
The theorem assumes neither fairness nor eventual external responses.

| Obligation | Evidence in the kernel | Limit |
| --- | --- | --- |
| Semantics | [PsiCore](PsiCore.lean) defines the state and actual step function independently of rank evidence. | Closed workers, atomic instruction steps, no external resources. |
| Certificate | [Workers](Workers.lean) checks every held-to-requested edge, ownership, empty return and prior publication. Strict descent rules out a blocked group. | An earlier publication by the same worker must justify a wait. Ranks are byte-sized. |
| Extraction and translation | [PsiImage](PsiImage.lean) proves round-trip decoding. `launch_exact` requires the image to equal the canonical encoding of the entire reference and that reference to pass admission. | Exact identity of worker order and operations. No general source lowering or optimization proof. |
| Execution | [PsiRefinement](PsiRefinement.lean) simulates each real step and transfers actual refusals. [PsiRuntime](PsiRuntime.lean) proves the first-enabled scheduler finishes by counting remaining instructions. | The executable is interpreted directly in Lean. The saved profile uses a separate refinement below. |
| Byte admission | [PsiBoundary](PsiBoundary.lean) proves `runBytes_sound` from success on three byte arrays to the exact code and certificate, all-schedule safety, and a completed reachable run. | The [file runner](PsiRun.lean) handles OS reads, reporting and exit status. |
| Saved publication | [PsiPublish](PsiPublish.lean) proves `publish_exact`. [PsiSaved](PsiSaved.lean) proves `saved_exact` and `saved_refines` from the input bytes, reusing the same admission theorem. | One worker, exact byte identity. |
| Production steps | [PsiProduction](PsiProduction.lean) proves flag transitions agree with the thread semantics, including refusal, and proves progress through every prefix to an unlocked return. | The model represents the ordinary interpreter's two 16-element tables. |
| Observation | [PsiSaved](PsiSaved.lean) proves `receipt_sound`. A successful receipt contains a snapshot of a reachable state at every instruction boundary and the exact remaining instruction head. | The executable, decoder, host I/O and accuracy of observations are trusted. An absent or forged trace cannot establish behavior of an arbitrary binary. |

The exact validator recomputes the entire synchronization program. It
never accepts a supplied list of dependencies as complete. A compiler
cannot set an acceptance flag, replace an operation with a different safe
one, or add a hidden worker to the executable tail. Failure has no fallback
to another interpreter. `runBytes` checks sizes after reading the files.
The proof gives no resource guarantee about reading arbitrarily large files.

## Format

All fields are bytes. The image starts with ASCII `PSISYNC`, version 1,
then a worker count from 1 to 16. Each worker has a count from 1 to 64
including its return, then that many opcode and operand pairs. The allowed
pairs are acquire (170), release (171), complete (172), wait (173), and
exactly one final unit return (6, 0). The first four take a nonzero ID.
No optional fields or trailing bytes are allowed. The separate certificate
is exactly 15 bytes. Byte `i - 1` ranks lock `i`. Acquiring while holding
another lock requires the new rank to be strictly smaller.

## Coverage and assumptions

* There are zero project axioms or unproved simulation premises in the
  restricted result. The build checks the exact Lean dependencies
  `propext`, `Classical.choice` and `Quot.sound`. The theorem depends on the
  Lean kernel and the stated definitions representing the intended model.
  Running the code additionally trusts the pinned Lean evaluator and
  runtime, file I/O, host environment and invocation. The Python driver
  builds and invokes the runner. Its success report is outside the proof.
  The focused build checks ten Lean modules. Three small entry modules
  perform I/O. The compact interpreter has no production compiler dependency.
  For saved execution the observer and its compilation remain trusted.
  Runtime trace comparison can detect a divergent run after it executes.
  It cannot prove the observer will return or will report faithfully.
* Four of seven lowered operations are represented. Callback (174) needs
  callee and reentry semantics, IRQ use (175) needs preemption and masking
  semantics, and try-lock (176) needs its success and failure branches.
  Admission rejects all three, signal reset, rank references, atomics,
  branching, calls, tasks, foreign providers and other effects.
* The dedicated compact interpreter is proved. Of six production families,
  one has a checked trace path for a restricted program. Raw self-host
  interpretation bypasses the independent checker. Rust interpretation,
  native execution in both compilers and both Wasm paths remain outside.
  No production family has a complete implementation refinement proof.
* The eight tracked Omega `*.psi` fixtures exercise the Rust portable
  artifact envelope. Seven decode after regenerating six provider fixtures
  at marker 323. One obsolete marker 289 is intentionally rejected.
  **0/8** qualify for this synchronization profile. The shared examples
  are synthetic. Real program coverage remains unmeasured.

## Remaining obligations

1. Bind ordinary source lowering to the independent reference, including
   worker discovery, control flow, effects and exact resource identities.
2. Prove the production decoder and step implementation refine the model,
   including every blocking or fault outcome. Bind the observer binary
   and route every claimed verified launch through admission.
3. Extend operations only with a checked meaning and proof of coverage.
   Bind linked entries, call targets and providers for each backend and
   reflect blocked groups as in [Refinement](Refinement.lean).
4. Account for memory ordering, interrupts, scheduler capacity and provider
   failure or blocking. Track admissions against a fixed source corpus.
