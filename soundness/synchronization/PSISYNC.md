# Deadlock freedom for the PSISYNC v1 executable

The regular Psi publisher erases lowered lock instructions. Checking a
summary and then running different bytes would leave a gap. This profile
keeps the complete executable stream of every worker. One Lean loader
matches that stream to a separately supplied canonical program, checks
the proposed ranks and passes the decoded instructions directly to a
closed interpreter. Both producers can be wrong without invalidating the
safety theorem.

## Run the boundary

Use the repository's pinned Lean from the repository root. The first
command builds the seven Lean modules in a fresh directory, checks axiom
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
| Execution | [PsiRefinement](PsiRefinement.lean) simulates each real step and transfers actual refusals. [PsiRuntime](PsiRuntime.lean) proves the first-enabled scheduler finishes by counting remaining instructions. | The executable is interpreted directly in Lean. Ordinary saved Psi is outside this path. |
| Byte admission | [PsiBoundary](PsiBoundary.lean) proves `runBytes_sound` from success on three byte arrays to the exact code and certificate, all-schedule safety, and a completed reachable run. | The [file runner](PsiRun.lean) handles OS reads, reporting and exit status. |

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
  Seven local Lean modules are in the proof build and one thin Lean module
  performs I/O. No producer, native backend or regex projection is part of
  the proof chain.
* Four of seven lowered synchronization tags are represented, with
  restrictions. Callback (174), interrupt use (175) and try-lock (176)
  are excluded. So are signal reset, IRQ masking, rank references, atomics,
  branching, calls, dynamic tasks, foreign providers and other effects.
  Unknown operations are rejected.
* One dedicated launch path is covered. Six production families remain
  outside, counted as Rust and self-host times interpreter, native and
  Wasm. The conventional engines retain their existing admission rules.
* At Omega revision `92b750035c8`, all eight tracked `*.psi` fixtures use
  the ordinary artifact envelope and were refused by the runner. That is
  0/8 on a compatibility sample.
  The shared two-worker fixture is synthetic. Production coverage is
  unmeasured until a representative source corpus has independent references.

## What would extend the guarantee

1. Bind ordinary source lowering to the canonical program. For Rust, a
   protocol summary can conflate release, publication and reset. Require
   complete operands, resource identity, worker discovery and control flow
   from the original input. For self-host, establish the same correspondence
   before erasure. Track accepted real programs against a fixed corpus.
2. Validate ordinary saved Psi with a versioned representation that retains
   effects. Prove actual interpreter steps and blocked groups refine the
   checked semantics. Stock wire tags 170 and 171 already mean other things.
3. Bind the linked image, selected entry, call targets and providers. For
   each translation prove step preservation and reflection of all blocked
   groups, as in [Refinement](Refinement.lean). A forward simulation alone
   can miss newly introduced stalls.
4. Account for memory ordering, interrupts, scheduler capacity and provider
   failure or blocking. Each extension needs a checked contract or a proof
   of the behavior it replaces. Keep unsupported paths outside admission.
