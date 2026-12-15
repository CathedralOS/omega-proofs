# Hosted Psi with ordinary and strict entry points

> Historical baseline. See [mandatory admission](PSISYNC-MANDATORY.md) for the current checks.

Omega `e2211d315f2` admits some programs outside the serial profile on
ordinary hosted paths. Such a run can succeed with an empty `psi.dispatch`.
A deployment that needs mandatory serial admission must use a strict host
entry. A retained dispatch is an audit output. It cannot authorize a launch.

## What the checker proves

[The gate](PsiHostedGate.lean) distinguishes refusal, an unreported
compatibility run, and a reported installation. Byte mismatch always
refuses. After capture and policy checks succeed, a link mismatch refuses
in either mode. If capture or policy checking fails, only ordinary,
unforced requests can take the unreported branch.

[The row proof](PsiHostedRows.lean) connects the mode choice to the typed
input stream. Given complete capture when capture succeeds, any occurrence
of an Other row with code 170 through 176 or 255 forces rejection, including
in a dormant body. A fence with matching image bytes and no forcing rows
takes the ordinary fallback and fails strict admission. The proof preserves
the distinction between may-block declarations and suspensions.

[The launch theorem](PsiProviderIdentity.lean) combines the gate, link and
execution rules. Success on a required path implies serial admission.
On a compatibility path the theorem requires the reported branch decision.
The decision precedes execution. Neither case uses a trace. The theorem
gives exact semantic bytes, entry, descriptor list and linked bodies,
a start state and exclusion of internal deadlock and guest reentry along
every modeled execution. It allows external waiting and makes no
termination or fairness claim.

For a fixed publication and installed graph, any two successful replays
resolve every slot identically, even with different proposed live sets.
The origin at each site determines whether it consumes a provider edge.
Removing the direct-call prefix and aligning those edges recovers the
exact local provider IDs. The result includes repeated and dormant sites.
A different legitimate installation can select a different offered provider.
A host fact identifies an adapter class. The OS resource and the
implementation of that class remain trusted.

Paired replay checks each launch independently against the same
publication. The [paired theorem](PsiProviderIdentity.lean) proves that
equal installed bytes, selected entry, descriptor list and body graph
imply equality of every selected provider. With the same environment
contract, paired launches have the same reachable stacks and states
under all modeled calls and resumes. The caller can reorder the binding
table without changing its meaning. Two otherwise valid
installations with different provider choices fail this stronger check.

[The ordering proof](PsiAtomicPolicy.lean) covers load, store, swap,
read-modify-write and both compare-exchange forms. Both decoded matrices
must match an independent rule for all five orders. An illegal access
maps to 255 and cannot run under either mode given faithful extraction.
[The loan proof](PsiGuestLoans.lean) shows that one-level constructor checks
preserve atomic type and bounds along nested guest loans. An eligible
constructed backing cannot reach external storage. Expiration stops
forwarding. Scalar transfer then refines the existing serial step.

## Trust and coverage

The [22-file manifest](PSISYNC-HOST-SPLIT.sha256) and the Lean source
readers for [admission](PsiHostedAdmissionCheck.lean) and
[ordering](PsiAtomicPolicyCheck.lean) detect implementation drift.
The latter reads the active self-host machine-body scanner, Rust order
predicates and Rust wire numbering. The checks do not prove parsing,
wire decoding, lowering, completeness of event extraction, construction
of private views or equivalence of the executable to reviewed source.
They retain the [host contracts](PSISYNC-HOST.md#trust-ledger), including
adapter selection, exclusive invocation ownership and faithful runtime
steps. The added loan model requires private guest constructors and
accurate lifetime and type checks. The kernel uses no new project axioms.

The v6 source register still has **1 of 6 mandatory families**. This host
review adds no mandatory family. The earlier 21-tag inventory used a
retired self-host vocabulary. It is not a coverage count for the current
compiler. On this checkout the restricted source checker admitted 0 of 2
applications, 0 of 387 program samples and 2 of 1,577 specification samples.

## Installation measurements

The Rust compiler built from the reviewed revision on Linux x86-64
produced the following results. Only the source measurement above
covers all program samples. The application inventory includes both
current entry points. Direct replay checked 1 of 2. Bare saved replay
checked 0 of 2. The compiler application hit the 440-second publication
limit in the unoptimized Rust build. Its safety is undetermined.

| Input | First projected tag | Direct | Bare saved image |
| --- | --- | --- | --- |
| `source/application/construction/main.omg` via its Build | 121 | Checked | Missing provider |
| `source/application/main.omg` via its Build | Publication timeout | No image | No image |
| `samples/programs/algorithms/bubble_sort/main.omg` via its Build | 121 | Checked | Missing provider |
| `samples/spec/language/atomic_boolean_store/main.omg` | 76 | Uncertified | Uncertified |
| `samples/spec/build/program_launch_grant/valid/main.omg` as standalone source | None | Checked | Checked and paired |

Construction's publication and direct image matched across 67,631,497
bytes. Replay checked entry 1, 787 machines, 133,660 rows and 46 binding
slots. It rejected substitution of provider 20 for 19 at boundary 4,
a changed entry and a single byte change, each tested separately.
The neutral standalone control paired across all 512 rows. Its sibling
Build and the separate `verification/math_proofs` sample failed compilation
in additional probes and receive no credit.

## Reproduce

Run in the proofs checkout with `OMEGA` set to the reviewed Omega tree.
The first command checks the complete synchronization theory. The second
measures the frozen source subset independently of the retired vocabulary.
The third checks current host sources, policy and mutation controls.

```sh
python3 -B verify_soundness.py --synchronization
python3 -B verify_soundness.py --psi-source-measure "$OMEGA"
python3 -B verify_soundness.py --psi-host-review "$OMEGA"
```

For the application census, set `PSISYNC_OMEGA_BIN` to the compiler built
from that same checkout and pass a new directory. This also exercises an
ordinary fence and a positive direct program control.

```sh
python3 -B verify_soundness.py --psi-host-review "$OMEGA" split-results
```

The census independently publishes each image, uses a one-unit work
budget to observe installation, and compares retained bytes, selected
entry, projection and dispatch in Lean. A missing provider, an empty
dispatch or a timeout earns no credit. Saved replay uses the bare image.
When both launches produce evidence, the census also checks paired
identity. The original strict-only checkout checks, including the old
source manifest, remain separate. The full historical checkout integration
command still requires the matching pre-retirement tree.

For a single installation, supply an independently inspected publication
report, the expected machine ID, and both executable files. Add a second
dispatch and retained image to verify paired identity. Omitting the entry
and files only checks a projection.

```sh
python3 -B verify_soundness.py --psi-dispatch inspection.txt direct/psi.dispatch \
  "$ENTRY" published.psi direct/program.oterm saved/psi.dispatch saved/program.oterm
```
