# Structured synchronization workers

PSISYNC v2 is an opt-in extension. The v1 Lean modules, kernel commands,
saved PSITERM vocabulary and theorem are unchanged. Both producers emit
the same [45-byte example](examples/nested.psisync). Admission reads a
separate [reference](examples/nested.sync) and [rank table](examples/nested.ranks).
The interpreter executes the decoded trees. It has no trace input.

## Run the extension

With the pinned Lean toolchain, run the following from the proofs root.

```sh
python3 -B verify_soundness.py --psi-nested
ex=soundness/synchronization/examples/nested
python3 -B verify_soundness.py --psi-nested deliver "$ex.sync" "$ex.psisync" "$ex.ranks"
build=$(mktemp -d)
python3 -B verify_soundness.py --psi-build-nested "$build/omega-psi-nested"
"$build/omega-psi-nested" skip "$ex.sync" "$ex.psisync" "$ex.ranks"
```

The standalone host supports two repeatable policies. `deliver` takes
every declared interrupt and `skip` takes none. The admission decision is
identical under both policies. The theorem permits a different choice at
every site and arbitrary worker interleavings. The scheduler chooses the
first enabled worker at each step.

## Format and limits

The prefix is ASCII `PSISYNC`, version byte 2 and one worker-count byte.
Each of 1–16 workers starts with its total node count (1–64). Nodes occupy
two bytes each, opcode followed by resource or site ID (1–15). Unit return
uses operand zero. Each reference line lists the nodes of one tree in
prefix order. The number of children follows from the opcode.

| Reference | Opcode | Children, in order |
| --- | --- | --- |
| `return` | 6 | None. Pop the current activation or finish the worker. |
| `acquire:N` | 170 | Continuation after exclusive acquisition |
| `release:N` | 171 | Continuation after releasing this activation's lock |
| `complete:N` | 172 | Continuation after latching a signal |
| `wait:N` | 173 | Continuation after observing a latched signal |
| `callback:N` | 174 | Inline callback body, suspended caller's continuation |
| `irq:N` | 175 | Inline handler starting with `acquire:N`, interrupted continuation |
| `try:N` | 176 | Entire success branch, entire failure branch |

For example, `try:1 release:1 return return` acquires and releases lock 1
when free. If another worker holds it, the attempt immediately takes the
last return. The certificate never selects an outcome. A worker cannot
try a lock it already owns, including through an older frame.

A callback ID labels a site with a fully supplied body. An IRQ represents
a single possible delivery at this exact point. A handler can itself
contain explicit preemption sites. No hidden callback, dynamic lookup,
arbitrary hardware interrupt, priority rule or mask is implicit. The
handler must begin by acquiring the declared lock. Unsupported schedules
outside these semantics require another proof before admission can expand.

Every branch and nested return consumes a node. The 15-byte certificate
uses v1's descending lock ranks. Blocking acquisitions must descend from
all active and suspended holds. Try-lock adds no blocking edge, but success
adds ownership for subsequent checks. The checker verifies both arms.
A wait needs a previous local publication. Resume is checked without
relying on a child publication, even though the runtime retains it.

## Proof and release requirements

* [Conservative extension](PsiNestedConservative.lean) proves identical
  shape checks, rank checking, optional step results and finished states
  for embedded v1 workers. No v1 encoding equals a v2 encoding.
* [Admission](PsiNestedAdmission.lean) proves exact agreement between
  the independently parsed reference, complete [wire image](PsiNestedImage.lean)
  and certificate check. Both arms and all suspended continuations are
  included. An unsupported encoding or extra byte fails closed.
* [Ownership](PsiNestedOwnership.lean) proves disjoint ownership, exact
  suspension and restoration, and that a child cannot unlock a caller's
  lock. [Safety](PsiNestedSafety.lean) proves ownership on the success
  branch exactly when the attempt finds the resource free. A
  [two-worker witness](PsiNestedWitness.lean) reaches both outcomes.
* For every admitted program, `omega_nested_deadlock_free` excludes a
  blocked group at every reachable state. The group may contain individual
  suspended activations. Each waits for its immediate child. Following
  those dependencies leads to active frames whose lock waits would have
  to descend strictly around a closed group.
* [Termination](PsiNestedRuntime.lean) is separate. Each actual step
  decreases a finite measure of remaining tree nodes, including every
  saved continuation. No infinite advancing schedule exists, and a
  maximal schedule finishes all workers. The two concrete drivers return
  successfully. There is no claim about host starvation, arbitrary loops,
  real-time delivery or scheduler fairness.
* The release checks validate the exact Lean axiom reports. No new project
  axioms, compiler correctness premises or host liveness assumptions enter
  the theorem. The [v1 host contracts](PSISYNC.md#trusted-assumptions-and-coverage)
  still apply to the compiled and interpreted hosts.

The seven operations are covered within this structured executable
language. Arbitrary Omega source lowering, the ordinary saved interpreter,
external providers, actual hardware delivery and native translation have
separate obligations. The v1 saved synchronization profile still accepts
only four effects.

## Rust saved artifacts

The [portable reader](PsiPortable.lean) is a separate executable profile.
It projects the complete unit-call graph from a Rust PSIART v4 artifact
with PSITERM 323/143. It requires entry 1, 1–16 machines in ID order,
one block per machine, at most two direct zero-argument calls per block,
and a unit return. Both executable tables must agree. All retained
machines must match the independent reference, including unreachable
ones. Every call must target a later machine in the same table.

[Admission](PsiPortableAdmission.lean) checks this graph and passes it
directly to the [stack interpreter](PsiPortableCalls.lean). The theorem
`portable_safe` proves that every reachable stack advances or has
returned, no infinite advancing execution exists and the driver completes.
The interpreter has no provider dispatch, synchronization primitive or
host call. This result is distinct from the concurrent-worker theorem.
The reader checks framing but does not authenticate publication metadata
or recompute fingerprints. Those fields cannot supply instructions. The
Rust decoder comparison is a regression test, not a refinement proof.

Run from the proofs root with `OMEGA` set to the Omega checkout.

```sh
ex=soundness/synchronization/examples
fixtures="$OMEGA/tests/fixtures/providers/pass/source_provider_choices"
python3 -B verify_soundness.py --psi-portable "$ex/unreached_helper.calls" "$fixtures/unreached_helper.psi"
build=$(mktemp -d)
python3 -B verify_soundness.py --psi-build-portable "$OMEGA" "$build/omega-psi-unit"
"$build/omega-psi-unit" "$ex/unreached_default.calls" "$fixtures/unreached_default.psi"
python3 -B verify_soundness.py --synchronization "$OMEGA"
```

The build and integration checks exercise all eight tracked Rust fixtures.
The compiler-side test `saved_sync_coverage` checks the same graph shapes
using the ordinary Rust decoder.

| Fixtures | Result |
| --- | --- |
| `unreached_default`, `unreached_helper` | Admitted. Only unit calls and returns can execute. |
| `reached_default`, `override`, `missing`, `foreign_default` | Rejected. Reachable provider demands need a provider contract. |
| `linux_x86_64` | Rejected. Scalar operations, control flow and value returns are outside this profile. |
| `linux_x86_64.pre_namespace` | Rejected. Retired format marker 289. |

The two hosts prove mandatory admission for their own execution functions.
General Omega launchers, user-supplied binaries and native linking remain
outside both guarantees.
