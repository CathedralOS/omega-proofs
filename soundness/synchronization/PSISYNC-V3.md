# Certified Psi execution in PSISYNC v3

V3 is an admission envelope and a production entry point. It preserves
the [v1](PSISYNC.md) and [v2](PSISYNC-V2.md) instruction sets, size limits
and kernels. It adds no new instruction. Only a successful **execution**
by `omega-psi-production` carries the v3 guarantee. An issuer, a producer,
an inspection command or a previous execution cannot authorize a run.

## Build and run

Run from the proofs checkout with the pinned Lean toolchain. Set `OMEGA`
to the matching Omega checkout for the cross-repository release check.

```sh
python3 -B verify_soundness.py --synchronization "$OMEGA"
work=$(mktemp -d)
host="$work/omega-psi-production"
python3 -B verify_soundness.py --psi-build-production "$host"
ex=soundness/synchronization/examples/nested
printf '%s' '20261212-release' > "$work/current"
"$host" issue v2 "$work/current" "$ex.sync" "$ex.psisync" "$ex.ranks" "$work/evidence"
"$host" deliver v2 "$work/current" "$ex.sync" "$ex.psisync" "$work/evidence"
"$host" skip v2 "$work/current" "$ex.sync" "$ex.psisync" "$work/evidence"
```

Use a deployment-controlled **current generation** file of exactly 16
bytes. The example value is for the demonstration. Change the value
when retiring evidence, even for a byte-identical redeployment. The
operator must supply the intended reference and current generation
independently of the artifact and evidence. A caller controlling all
inputs can choose an old deployment. There is no clock, signature,
publisher identity or persistent rollback counter in the checker.

`issue` validates the proposal and writes a new file exclusively. It
executes no guest steps. `deliver` and `skip` use the frozen first-enabled
driver with either interrupt policy. They require the full envelope.
The [host](PsiProductionKernel.lean) reads each file once. Only the
[checked request function](PsiEntry.lean) can produce a completed
response. Unknown selectors, extra arguments, missing files, superseded
generations and malformed certificates cannot select another interpreter.
The standalone release test is `python3 -B verify_soundness.py --psi-production`.

## Certificate and instruction identity

| Selector | Byte | Image and executable |
| --- | --- | --- |
| `v1` | 1 | PSISYNC v1. Each decoded row becomes an exact straight-line tree. |
| `v2` | 2 | PSISYNC v2. All branches, bodies and continuations come from the checked trees. |
| `saved` | 3 | Self-host PSITERM 321/144. Verified instruction fetch must agree with the complete canonical saved image. The row becomes a straight-line tree. |

The envelope concatenates ASCII `PSICERT`, byte 3, 15 proposed rank
bytes, the selector byte, 16 generation bytes, every reference byte
`b` encoded as the pair `[1,b]`, byte 0, and the entire image. Even a
different final newline changes the binding. [Certificate injectivity](PsiCertificate.lean)
proves that two well-sized bindings cannot share evidence unless all
fields agree. This uses exact byte equality with no hash assumption.

[Admission](PsiGate.lean) extracts only the proposed ranks and reruns the
selected frozen checker on the supplied reference and image. It reconstructs
the envelope and requires exact equality. A different valid rank assignment
can serve as a new proof. A copied acceptance bit, a naked rank vector or
evidence issued for another equally safe program cannot authorize entry.
The production executor consumes the resulting immutable workers without
another load, callback to the host or untrusted resume state.

## What Lean proves

* `loaded_exact` ties each worker to the reference and full input bytes,
  including the fetched saved instructions. V1 and saved workers use
  [the conservative embedding](PsiNestedConservative.lean), whose optional
  steps include refusals. All three formats use the same v2 step function.
* [ProductionReachable](PsiClosure.lean) starts only from the executable
  `start` result and advances by the actual kernel transition. It takes
  no admission or trace premise. `origin` recovers the same program and
  a verified execution for every reachable snapshot. `reachable_iff`
  proves that some state is reachable exactly when admission holds.
  `missing_rejected` and `stale_rejected` exclude even an initial state.
* `production_deadlock_free` proves the requested implication.
  `production_safe` needs only reachability. It excludes closed groups of
  blocked workers and suspended frames and proves exclusive ownership and
  progress under arbitrary worker choice and per-site delivery.
* `run_safe`, `run_iff` and `request_exact` relate the executable driver
  and command to those states. Both concrete drivers complete on admitted
  finite trees. This says nothing about starvation or livelock of a host,
  arbitrary loops, interrupt hardware or external providers.

## Saved tag disambiguation

Self-host vocabulary 143 uses wire tag 188 for scalar square root.
Vocabulary 144 uses the same number for a unit lock acquisition. The
reader maps a square root with a nonzero floating-point destination to
internal tag 192 and rejects 192 on the wire. A canonical lock has no
destination. The projected `sourceTagExact` theorem proves that every
canonical synchronization tag with zero destination survives unchanged,
and that noncanonical zero-destination synchronization headers fail.
The loader recomputes the vocabulary from the whole table before use.
Both frozen wire encodings remain unchanged.

## Raw entry inventory and trust boundary

[RawGuard](PsiRawGuard.lean) proves that the one-based scan covers the
live operation table, both span lookups stay live, and every modeled raw
gate requires an ordinary module. Even a forged resume or permissive
auxiliary predicate cannot override the scan. [Isolation](PsiIsolation.lean)
proves that no admitted image has the required Rust PSIART or bare PSITERM
323 header. For self-host PSITERM the required magic and recomputed
vocabulary imply raw refusal. `raw_gate_clear` also covers arbitrary
in-memory modules independently of any certificate. The shared dispatch
loop supports Application, Host, BuildRequests and BuildPlan. Even when
called without startup, `no_raw_resume` excludes a certified image and
`loop_plain` requires each fetched row to be live and ordinary for every
supplied block and program counter.

The [source projection](psi_guard.py) inventories 63 public interpreter
machines with literal `PsiModule` signatures. It recognizes 27 dispatch
APIs, including delegated wrappers, and classifies 36 construction, codec,
inspection and storage APIs. A new unclassified signature fails the check.
It checks the private evaluator callers and decoder marker checks as well.

| Route | Enforcement |
| --- | --- |
| Plain launch, activation, build and host initialization | The observation check requires ordinary vocabulary and live layout. |
| Direct step, host loop and build step | The module is immutable for one guarded dispatch. A resumed block and instruction must be live. |
| Direct evaluation, build calls, host argument and return access | Public indexed helpers check the live module. The internal fast path has restricted callers. |
| Provider request, result, argument, resume and output continuation | Ordinary module checks precede guest continuation. Pending provider replies also need the matching live cursor. |
| Byte and line input resumes | Check ordinary execution before writing a reply into guest memory or consuming a pending read. |
| Batch and environment wrappers | Delegate to checked entry points. |
| Rust inspection, saved run, embedding and backend inputs | Distinct artifact formats and custody checks. Ordinary authorization never returns a v3 completion. |
| Earlier v1/v2 hosts and Rust unit-graph reader | Retain their separate guarantees. They cannot issue a v3 completion. |

The mathematical result depends only on Lean's reported standard axioms.
The release suite checks each report. Running the binary trusts its build,
Lean runtime, OS, file delivery and the operator's reference and generation.
The additional correspondence to Omega source trusts the restricted Python
recognizer, its inventory and abstraction of dispatch guards, and faithful
compilation. The projection is not a verified Omega frontend. Rust loading
and custody have regression checks and header separation. Their entire
implementations have no refinement proof here. Neither compiler's optimizer
nor a guest native or Wasm backend is trusted to preserve this guarantee.

## All eight Rust fixtures

The [unit-graph profile](PSISYNC-V2.md#rust-saved-artifacts) remains separate.
None of the eight Rust PSIART fixtures is a PSISYNC worker image.

| Fixture | Unit reader | Reason |
| --- | --- | --- |
| `unreached_default` | Admit | Only unit returns. |
| `unreached_helper` | Admit | Direct call to machine 3, then return. |
| `reached_default`, `override`, `missing`, `foreign_default` | Reject | Reachable provider demand lacks a verified provider contract. |
| `linux_x86_64` | Reject | Scalar operations, value returns and control flow are outside the unit semantics. |
| `linux_x86_64.pre_namespace` | Reject | Retired marker 289. |

Run `mbx test -p source-compiler --test saved_sync_coverage -- --nocapture`
from Omega. The Rust tests check the inventory, custody rejections and
format separation. The companion Lean suite tests both unit graphs and
requires the other six to fail during projection, before reference matching.
