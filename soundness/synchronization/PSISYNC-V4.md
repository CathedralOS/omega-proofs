# PSISYNC v4 for Linux x86-64

The first native profile runs one straight-line worker with private locks and
latched signals. Lean proves internal deadlock freedom for every execution of
the admitted instruction model. It also proves that each reachable machine
state corresponds to a reachable state of the [v3 production kernel](PSISYNC-V3.md).
This scope excludes native concurrency between workers.

## Frozen reference

The [baseline manifest](PSISYNC-V3.sha256) pins the 28 Lean files reachable
from the v3 production host and raw isolation proof at
[omega-proofs 6d12b9e](https://github.com/CathedralOS/omega-proofs/commit/6d12b9e2b1f4649cae08212172648676c3630194).
The matching interpreter checkout is
[Omega 12474b1](https://github.com/CathedralOS/Omega/commit/12474b138f6ad10722d3e2b2ac59d6699ed3f70a).
The synchronization suite and native build check the manifest. Runtime
admission uses exact byte equality. No digest or source projection grants
execution authority.

| Input | Native scope |
| --- | --- |
| Compact PSISYNC v1 | Exactly one worker, 0–63 operations and a unit return |
| Saved PSITERM 321/144 | Exactly one worker, 1–63 operations and a unit return |
| Structured v2, multiple workers, Rust PSIART, general native binaries | Rejected |

The v3 rank, ownership, signal and operand checks remain in force. Identities
range from 1 to 15. No user-supplied entry point, resume state, external call,
shared data, interrupt or callback is available in this profile.

## Reproduce

Use the pinned Lean toolchain, a system C compiler with Linux headers, and a
Linux x86-64 host that permits execution from a sealed memory file. From the
proofs checkout, run the native build and execution tests separately from
the portable proof suite. Set `OMEGA` to the matching interpreter checkout
for the additional source checks.

```sh
python3 -B verify_soundness.py --synchronization "$OMEGA"
python3 -B verify_soundness.py --psi-native
```

A complete example with an independently produced ELF follows.

```sh
set -eu
work=$(mktemp -d)
sync=soundness/synchronization
ex="$sync/examples/saved"
printf '%s' 20261212-release > "$work/current"

python3 -B verify_soundness.py --psi-build-production "$work/v3"
"$work/v3" issue saved "$work/current" "$ex.sync" "$ex.psiterm" \
    "$ex.ranks" "$work/saved.psicert"
python3 -B "$sync/psi_x86_emit.py" "$ex.sync" "$work/saved.elf"
python3 -B verify_soundness.py --psi-build-native \
    "$work/current" "$ex.sync" "$work/v4"
"$work/v4" saved "$ex.psiterm" "$work/saved.psicert" "$work/saved.elf"
```

For compact inputs use `v1` at issue and launch, and supply the compact
image. The deployer chooses the exact reference bytes and a 16-byte
generation at **host build time**. Replace the host when changing either,
and retire old hosts to prevent rollback. Launch accepts only the mode,
image, v3 certificate and proposed ELF. A successful native run exits
silently with status 0. Admission or file errors return 1, malformed command
lines return 2 and a failed Linux handoff returns 125.

## From Psi to instructions

The [emitter](psi_x86_emit.py) proposes a non-executable file. The evidence
bundle consists of that ELF, the Psi image and its v3 certificate. The
[validator](PsiNativeGate.lean) runs v3 admission and recovers the exact
single worker. It reconstructs the required x86 text and all 4096 ELF bytes.
This permits any producer that emits the canonical encoding. Even a different
safe executable, a modified loader field or one changed padding byte fails.

| Psi action | Register-only x86-64 sequence |
| --- | --- |
| Initialize | Clear EAX and EDX, irrespective of entry values |
| Acquire | Test lock bit in EAX, retry on carry, then set the bit |
| Release | Test lock bit in EAX, retry on no carry, then clear the bit |
| Complete | Set signal bit in EDX |
| Wait | Test signal bit in EDX, retry on no carry |
| Unit return | Set EAX to 60, clear EDI, invoke Linux exit |

The [linker](PsiElf.lean) lays out a static ELF64 executable with one
read/execute segment, no interpreter or relocations, and entry at
`0x400078`. It proves the loader fields, bounds and correspondence of
each executable byte to its mapped address.

## Proof obligations

* [Register agreement](PsiX86Registers.lean) relates 32-bit updates to
  the entire Psi lock and signal tables. [Source steps](PsiX86Source.lean)
  use v3 production reachability and preserve the selected environment.
  `source_blocked` reflects a refused Psi step even outside reachable states
  given matching registers, valid operands and unique holdings.
* [Machine semantics](PsiX86.lean) decode individual instructions from
  bytes. Taken backward branches are actual successors. A nonterminal
  machine with no forward successor counts as deadlocked, including a
  retry or an undecodable instruction.
* [Simulation](PsiX86Refinement.lean) proves a refused test would branch
  back to the same address with unchanged data registers. Every admitted
  instruction either leaves Psi unchanged or commits one exact source step.
  EAX is reused for the exit number only after the worker has finished.
* [Native reachability](PsiNative.lean) starts with a successful executable
  check and arbitrary initial register contents. `execution_admitted`
  recovers both admissions. `reachable_iff` proves the converse.
  `native_safe` needs only reachability and implies `native_deadlock_free`.
  The simulation and theorem require no observed trace.
* [Fetch identity](PsiNativeFetch.lean) proves that every remaining byte
  at every reachable instruction pointer is the byte at that ELF address.
  [Mapped progress](PsiNativeMemory.lean) then uses a five-byte fetch
  window, an entry-relative instruction pointer and the same decoder.
  The memory can change between steps wherever the load contract places
  no byte. Every such memory gives the same forward successor until exit.
* [Request identity](PsiNativeEntry.lean) proves that successful handoff
  returns the exact admitted input page. The [host](PsiNativeKernel.lean)
  reads the files once. Its [Linux adapter](psi_native_linux.c) writes
  those bytes to a fresh memory file, seals writes and size changes, and
  executes that descriptor. There is no fallback to a pathname or raw run.

## Remaining trust

The release suite checks the reported Lean axioms against per-theorem
expectations. The native result uses only `propext`, `Classical.choice`
and `Quot.sound`. Operational use requires a faithful toolchain and build,
correct policy selection, Lean runtime and file I/O, the C adapter, Linux
sealing and ELF mapping, normal instruction retirement with preserved
registers, and the specified exit syscall. Resource exhaustion, external
suspension and forced termination lie outside the model. The fetch proof
does not verify a processor implementation, speculation, shared-memory
ordering or an OS. Running an ELF directly carries no v4 guarantee.

The [direct Lean guard check](PSI_GUARD_SOURCE.md) checks five Omega
source files independently of the existing Python projection. The wider
package inventory, wrapper and decoder audit still uses Python. Neither
source audit is a premise of the native theorem. The general Omega native
backend, linking with libraries, multicore scheduling and shared data
require separate refinements.
