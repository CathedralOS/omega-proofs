# PSISYNC v4.1 for cooperative native execution

This Linux x86-64 profile runs **2–16 logical workers on one execution
thread**. It accepts structured PSISYNC v2 images through the frozen
[v3 production gate](PSISYNC-V3.md). [V4](PSISYNC-V4.md) remains the
separate single-worker ELF profile. Each structured tree contains at most
64 nodes including returns. Resource and activation IDs range from 1 to 15.

The [safety theorem](PsiCoopSafety.lean) excludes a deadlocked subgroup
even while unrelated workers can advance. It includes suspended callback
and interrupt owners. [Interleaving refinement](PsiCoopInterleave.lean)
covers every finite sequence of worker and interrupt choices. The proof
uses no observed traces or fairness assumption. No guest step starts a
second physical worker, spawns a thread or relies on inter-core visibility.

## Try it

Use the pinned Lean release, a system C compiler with Linux headers, and
an x86-64 assembler. From the proofs checkout, run the native suite and
the separate cross-repository checks. Set `OMEGA` to the Omega checkout
paired with the frozen v3 baseline.

```sh
python3 -B verify_soundness.py --psi-coop
python3 -B verify_soundness.py --synchronization "$OMEGA"
```

The [three-worker example](examples/cooperative.sync) exposes the try-lock
outcome and interrupt choice through the final signal word.

```sh
set -eu
work=$(mktemp -d)
ex=soundness/synchronization/examples/cooperative
printf '%s' 20261212-release > "$work/current"
python3 -B verify_soundness.py --psi-build-production "$work/v3"
"$work/v3" issue v2 "$work/current" "$ex.sync" "$ex.psisync" \
    "$ex.ranks" "$work/evidence"
python3 -B verify_soundness.py --psi-build-coop \
    "$work/current" "$ex.sync" "$work/coop"
: > "$work/default"
printf '\000\000\020\001' > "$work/contended"
"$work/coop" single "$ex.psisync" "$work/evidence" "$work/default"
"$work/coop" single "$ex.psisync" "$work/evidence" "$work/contended"
```

The default run finishes with zero locks and signal word 4. Worker 1
acquires lock 1 and publishes signal 2. In the second run, worker 0
retains lock 1 while entering a callback and its interrupt handler.
Worker 1 fails its try-lock and publishes signal 3. The handler publishes
signal 4. The final signal word is 24 and the locks are clear.

The deployer pins a 16-byte generation and the exact reference at build
time. Change the generation and retire the old host when replacing a
deployment. Only the `single` selector is supported. Errors return nonzero.
There is no raw entry, user-supplied state or multicore mode.

## Scheduling and resource semantics

One optional preference byte is consumed per committed transition. Bits
0–3 select a zero-based worker and bit 4 requests delivery at an interrupt
site. If that worker is blocked or finished, the scheduler scans all
workers in index order. After the preferences run out, it prefers worker
0 and skips interrupts. Reserved bits, out-of-range workers and more than
1,024 preference bytes are rejected before scheduling.

The compiled Lean scheduler owns the worker trees, local holdings,
suspended frames and two shared 32-bit words. A scheduling decision spans
one complete Psi operation, including any native register call and its
checked return. No other logical worker can observe an intermediate state.

| Operation | Effect |
| --- | --- |
| Acquire | Test and set a lock bit. A busy lock disables this choice. |
| Release | Check local ownership and clear the bit. A child cannot release a caller's hold. |
| Complete | Set a latched signal bit. Repeated publication is idempotent. |
| Wait | Test the shared signal bit. V3 still requires a prior guaranteed publication by this worker. |
| Try-lock | Use the previous bit returned by test-and-set to choose the success or failure tree. Only success adds an owner. |
| Callback | Suspend the caller with its holds intact and start with no local holds. |
| Interrupt | Skip or enter the verified handler at that site. Delivery can change at each choice. |

A nested return restores its caller only after releasing local locks.
Each lock has capacity one across all active and suspended frames.
Counting semaphores, external events and arbitrary asynchronous interrupt
delivery remain outside this profile.

## Evidence and proof boundaries

1. [Admission](PsiCoopAdmission.lean) reruns v3, requires a structured
   multi-worker artifact and checks all 624 linked bytes. Every reachable
   boundary implies admission. Stale and missing evidence exclude launch.
2. [Instruction semantics](PsiCoopISA.lean) prove that each five-instruction
   register primitive returns the updated word and the prior bit for
   arbitrary scratch registers and initial carry. [Slot layout](PsiCoopTable.lean)
   proves that every permitted call selects exactly its 13 bytes.
   The [entry proofs](PsiCoopEntry.lean) cover progress at every intermediate
   instruction and refusal of inconsistent replies before commit.
3. [Shared state](PsiCoopShared.lean) relates the two words to every
   worker, including suspended frames. [Step equality](PsiCoopStep.lean)
   covers both successors and refusals. [Safety](PsiCoopSafety.lean)
   establishes exclusive ownership, partial deadlock exclusion and progress
   for either delivery choice. Reachability projects in both directions.
4. [The generic interleaving lemma](PsiCoopInterleave.lean) requires
   one-step projection equality and invariant preservation. A future backend
   can instantiate it for its own machine state. The x86 instance proves
   equality for all choice lists, including prefixes ending in refusal.
5. [Scheduler selection](PsiCoopScheduler.lean) can select any enabled
   worker and cannot report an empty queue with work pending.
   [Coverage](PsiCoopCoverage.lean) proves that every legal prefix fits
   the preference format. [The budget](PsiCoopBounds.lean) counts nodes in
   worker trees and suspended continuations and decreases on every commit.
6. [The driver](PsiCoopDriver.lean) is shared by the IO host and the pure
   model. With the specified ABI results it completes on every admitted
   program and accepted preference list. Every successful commit preserves
   safety even when the reply is supplied independently. A malformed reply
   aborts execution. Completion excludes forced host suspension and I/O errors.

## Trust register

| Component | Enforced check | Remaining assumption |
| --- | --- | --- |
| V3 semantics | [Pinned baseline](PSISYNC-V3.sha256) and standard Lean axiom reports | Lean kernel and the stated synchronization model |
| Cooperative scheduler | Checked Lean source, exact optional step correspondence and decreasing budget | Faithful native compilation of Lean and its runtime, including single-threaded execution of the loop |
| [Host](PsiCoopKernel.lean) and [C adapter](psi_coop_linux.c) | [Review manifest](PSISYNC-V4.1.sha256), full table preflight, per-call byte comparison and reply validation | Correct IO, ABI marshalling, stable executable mapping, no extra side effects |
| [Assembly](psi_coop_bits.S) | All 48 entries checked against their instruction semantics, plus native ABI tests | Linux loader, valid caller stack, SysV return and faithful processor behavior |
| Deployment | V3 binds reference, generation, image and ranks | Trusted build and policy selection, retirement of superseded hosts |
| Omega source correspondence | [Five guard files](PSI_GUARD_SOURCE.md) and [direct package inventory](PSI_GUARD_INVENTORY.md) checked in Lean | File enumeration, lexical interpretation, well-typed names, remaining Python checks of wrappers, provider paths and decoding |

The source audits have no authority to admit a native run. The manifest
is a release regression check. Admission compares the linked table
byte-for-byte and validates every supplied image independently.

The cooperative theorem stops at scheduling boundaries and the specified
native primitive ABI. It does not establish a machine-code refinement of
the entire compiled Lean runtime. Physical multicore execution requires
separate atomicity, visibility, x86-TSO, preemption and scheduler proofs.
