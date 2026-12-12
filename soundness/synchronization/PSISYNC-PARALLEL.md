# PSISYNC parallel execution

The v4.2 profile gives each admitted worker a dedicated Linux thread.
The v5 extensions add AArch64 LSE and [scoped locks and bounded
repetition](PSI_SCOPES.md) to the PSISYNC reference language. Both targets
share the [v3 certificate checker](PSISYNC-V3.md). The [cooperative
backend](PSISYNC-V4.1.md) and its execution contract are unchanged.

**Claim.** For every reachable state of the admitted parallel machine,
no nonempty group of workers is internally deadlocked. This includes
states inside a callback or interrupt and after an atomic operation whose
caller has yet to resume. Unrelated workers may still be running. The
theorem needs no fairness, time bound, test trace or premise that a
particular schedule completed. Transfer to a running binary depends on
the contracts below.

## Run the checks

Use the repository Lean toolchain, Linux LP64 on x86-64 or little-endian
AArch64 with LSE, a system C compiler and assembler, and at least two CPUs
in the process affinity set. The native suite uses taskset for a negative
control. Run from the proof checkout. Set OMEGA to the matching Omega
checkout for the optional source audits.

```sh
python3 -B verify_soundness.py --synchronization "$OMEGA"
python3 -B verify_soundness.py --psi-parallel
```

The first command rebuilds the proofs and checks their axiom reports.
Omit the Omega argument to run the compiler-independent checks. The
second builds and runs the host, exercises contention with 16 workers,
checks all four formats, and tests stale, malformed and missing evidence,
an unsafe wait, restricted CPU affinity and changed linked code. On an
x86-64 workstation with qemu-user installed, the following additional
command cross-assembles the ARM64 primitives and checks their bytes,
return values and neighboring memory under emulation.

```sh
python3 -B soundness/synchronization/psi_parallel_arm_test.py
```

## Deploy a scoped example

```sh
set -eu
work=$(mktemp -d)
ex=soundness/synchronization/examples/scoped
printf '%s' 20261212-release > "$work/current"
python3 -B verify_soundness.py --psi-build-production "$work/v3"
"$work/v3" issue v2 "$work/current" "$ex.sync" "$ex.psisync" \
    "$ex.ranks" "$work/evidence"
python3 -B verify_soundness.py --psi-build-parallel scoped \
    "$work/current" "$ex.scoped" "$work/parallel"
"$work/parallel" deliver "$ex.psisync" "$work/evidence"
"$work/parallel" skip "$ex.psisync" "$work/evidence"
```

Both runs finish with two workers. The signal mask is 20 or 24. One
worker publishes signal 4. The second publishes signal 2 on try-lock
success or signal 3 on failure. This example has no interrupt. For an
interrupt example use the cooperative files, issue v2 evidence, and build
the parallel host with mode v2 and the cooperative.sync reference.

The host pins the mode, 16-byte generation and reference. Modes v1, v2
and saved accept their respective v3 inputs. Scoped mode pins the
original scoped source and independently reconstructs the v2 reference
before checking its evidence. Equivalent expansions may share evidence.
Rotate the generation and retire previous hosts on deployment changes.
The only run selectors are deliver and skip. No initial state, raw entry,
resume point or unchecked thread count can be supplied by the caller.

## Proof and implementation

| Obligation | Evidence |
| --- | --- |
| Admission | [Gate](PsiParallelGate.lean) checks the CPU configuration and the complete 36-byte linked instruction table before launching any guest. V3 binds the reference, generation, format, evidence and image. [Safety](PsiParallelSafety.lean) derives admission from reachability and excludes missing and stale evidence. |
| Atomics | [ISA semantics](PsiParallelISA.lean) decode three 12-byte slots. Each makes exactly one memory observation and returns its old bit, even with arbitrary initial scratch registers and changes between instructions. [Host conversion](PsiParallelHost.lean) checks the actual byte array, slot and address conversion to UInt32 and the retry, advance and error decisions. |
| Visibility | [Memory](PsiParallelMemory.lean) models x86 private store buffers with FIFO drains, forwarding and bypass. A locked operation drains the issuing buffer. The next atomic observation of the same cell sees the effect across private steps. Other cells are unchanged. |
| Preemption | [Transitions](PsiParallelRefinement.lean) separate the shared operation from its private return. A suspended worker owns the already committed result. Resumption cannot sample the cell a second time. Refusals leave the logical state unchanged. |
| Correspondence | [Progress](PsiParallelProgress.lean) lifts each permitted v3 step and proves equality of the reachable projected states. Every state with work pending has a continuation of lower remaining work. [Safety](PsiParallelSafety.lean) also preserves capacity one, signals, blocked groups and suspended frame safety. |
| Completion | [Scheduler](PsiParallelFair.lean) proves eventual logical completion under fair attempts. With the host loop guard and service of pending returns, all workers eventually reach their final local return. |

All seven structured operations are supported. An acquire or try-lock
sets a lock cell and uses its previous bit. Only an active owner may
clear it. Complete sets a latched signal. Wait checks the signal, subject
to the v3 guaranteed-publication rule. Callback and interrupt entry save
the caller and its locks. The model permits arbitrary allowed interrupt
choices. The CLI uses one fixed policy throughout a run.

The host creates a fresh process-local bank of zeroed, aligned 32-bit
words. Locks use indices 1–15 and signals 17–31. The [C adapter](psi_parallel_linux.c)
checks each call against its linked slot and rejects invalid addresses,
operations or results. [x86-64](psi_parallel_x64.S) uses LOCK BTS, LOCK
BTR and LOCK XADD of zero. [AArch64](psi_parallel_arm64.S) uses SWPAL
and LDAR. The [Lean host](PsiParallelKernel.lean) releases the start
barrier after creating the tasks, sleeps briefly on refusal, then joins
workers and combines their publications. CPU affinity allows physical
parallelism. Scheduling and oversubscription belong to Linux.

## Trust register and exclusions

* The Lean kernel and the stated transition and instruction semantics
  are trusted. The release checker verifies the named theorems against
  their standard Lean axiom sets. No project axioms are required.
* Actual execution assumes faithful Lean and C compilation, ABI and
  runtime behavior, correct policy generation and installation, immutable
  executable mappings, valid return addresses, reliable file reads and
  fresh process storage. The [review manifest](PSISYNC-PARALLEL.sha256)
  pins the IO loop, adapter and assembly. Table identity is checked at
  launch and each call. The entire host ELF and Linux kernel have no
  machine-code refinement proof.
* The memory theorem is restricted to these aligned, coherent cells and
  private ordinary memory. It assumes faithful instruction execution and
  a serialization of atomic observations respecting each worker's program
  order. In particular the ARM result requires this contract explicitly.
  Per-location coherence alone is insufficient. Shared payload data,
  arbitrary TSO or ARM programs, and general compiler reordering are
  outside the model.
* Service requires that from every point each worker eventually reaches
  its local guard and either finishes or attempts a step. Thread creation,
  wakeups, final OS joins and host I/O are external obligations. The
  deadlock theorem does not imply unconditional termination, starvation
  freedom or freedom from process failure.
* The scope extension retains the v2 bound of 64 expanded nodes per
  worker and the parallel gate accepts 1–16 workers subject to each
  format's stricter limits. Dynamic spawning, unbounded guest loops,
  arbitrary native binaries and the full Omega language remain outside
  the certified profile.
* [Direct guard checks](PSI_GUARD_SOURCE.md), [inventory](PSI_GUARD_INVENTORY.md)
  and [wrapper checks](PSI_GUARD_RESIDUAL.md) now cover the 25 classified
  dispatch roots directly in Lean. Python comparisons remain additional
  regression checks. Source selection, lexical and semantic interpretation,
  helper behavior and general compiler projections still require review.
  Neither the Python audit nor either compiler can authorize a parallel run.
