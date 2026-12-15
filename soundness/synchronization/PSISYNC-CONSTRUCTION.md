# Construction and internal deadlock

**Historical application.** [Omega retired the standalone constructor](https://github.com/CathedralOS/Omega/pull/18336).
The supported workload here is the seven-file `omega_construction`
application. The [hosted CLI](https://github.com/CathedralOS/Omega/blob/2d166b0e0d6f252135814cd9c9faa4158a53aaf9/source/application/build.omg)
uses an interpreted Build that selects a different product. It needs its
own [source, provider and runtime evidence](PSISYNC-HOSTED-CLI.md).

A Build can select the right three services while its executable contains
a different blocking call. Construction also writes to a host descriptor
from code without a `blocks?` annotation. Either discrepancy matters for
a claim about the application that actually runs.

[Construction.deadlock_free](PsiConstructionAdmission.lean) covers **every
reachable state** in the reviewed serial Rust Psi model. It applies to
the same immutable installed image for a direct or saved launch. The
environment may withhold a reply forever. An internal wait, reentry or
invalid code location is impossible. The proof supplies a permitted next
step for each running, unstopped state and each permitted execution
choice. A pending host wait requires a reachable running predecessor
and the exact granted Linux console read or write. A sponsor may pause
execution. Nothing here requires the program to finish, the host to
respond or the scheduler to be fair.

## Which evidence earns this claim

The existing service Build checker automatically selects the additional
review for the product `omega_construction`. The publication comparison
and the installation checker both apply it. A report, source survey or
successful Build alone cannot earn `construction-waits=checked`.
The following checks must agree on **one publication**.

| Evidence | Checked property |
| --- | --- |
| [Build and source inventory](PsiConstructionProject.lean) | The selected product, entry, three services and ordered filenames, sizes and BLAKE3 digests of all seven files match the reviewed revision. |
| [Source markers](PsiConstructionSource.lean) | The parser accounts for every explicit marker, reconstructing the exact order of 28 declarations and 55 calls across six product files. Comments and literals cannot supply marks. |
| [Declaration identities](PsiConstructionNames.lean) | Each of the 39 marked machines has the required package, full path, state, callable and semantic identity. Nested and specialized names must match their parent or template. |
| [Blocking calls](PsiConstructionGraph.lean) | All 28 marked application machines and 11 marked provider machines correspond to the declared graph. Repeated calls, unmarked machines and dormant code are included. |
| [Tail calls](PsiConstructionLoops.lean) | All six recursive groups have the required entry jumps, complete body partitions and successor transfers. Each region preserves its ordered marked calls and input operations after separating out the cyclic jump. |
| [All service sites](PsiConstructionSlots.lean) | The exact service sequences for 19 machines cover all 23 service instructions, including copied outputs, process exits and dormant slice methods. A raw write cannot replace a raw read even when both dispatch facts are 4. |
| [Executable providers](PsiSiteWire.lean) | Two fused Linux x86-64 selections and all eight candidate records match the reviewed profile. The provider, custodian and source package keys, methods, call targets, structural arguments, refinements and service ceilings must agree. |
| [Installation](PsiServiceAdmission.lean) and [control](PsiSiteExecution.lean) | Mandatory admission, immutable publication and provider agreement, checked VM translation and independent instruction decoding share the installed image. |
| [Provider selection](PsiConstructionAdapter.lean) | The active system Build has the four literal bindings. The reviewed Rust selector maps Linux x86-64 system calls 0 and 1 to read and write respectively. The two tables are checked independently. |
| [Runtime](PsiConstructionRuntime.lean) | A wait can only originate at a permitted descriptor. Its slot, declaration, completion bit, installed binding and Build policy agree. The first wait needs no prior host reply. |

`Construction.starts` supplies an actual initial state and equivalence
with the checked control interpreter. `Construction.deadlock_free` uses
the Rust selector and that equivalence for every reachable state. When
a descriptor is pending, `Construction.endpoint` locates its instruction
in the installed bytes and its owning machine under the console package
key. The reader is `LinuxX86ConsoleRaw::read` on slot 10. The writer is
`LinuxX86ConsoleRaw::write` on slot 11. These facts follow without an
execution trace.

The explicit workload checks the SDK inventory before compiling and
after both launches. `Construction.Adapter.pending` requires the selected
provider Build bytes and the Rust selector check. It connects the
method and system call of an outstanding descriptor to those tables.
[Adapter controls](PsiConstructionAdapterCheck.lean) reject both separate
and coordinated substitutions. The selector comparison covers a fixed
Rust fragment inside an independently pinned file. The binding accessor,
descriptor adapter and ABI implementation are all pinned for review.

## Why the second provider table matters

Construction has 665 local machines. The declaration table numbers the
public process exit as 673. The body table calls it slot 8. Both must
identify machine 9. The inspector reports the pair (8, 9), and the
installation grants the exit action to that target. Changing the body
target to machine 8 leaves the declarations and instruction stream
intact. Comparing only the declarations with the report misses that
change.

[ServiceAdmission.roster](PsiServiceAdmission.lean) proves the two
numberings agree with the ordered offers for every accepted service
installation. [SiteWire.providers](PsiSiteExecution.lean) proves that
a successful body check reads exactly the expected records from the
publication, including unused methods. The exit, output and console
profiles have separate policies. A matching candidate confers no
permission to use it. For example, the output profile includes the
console input candidates and leaves their slots unbound.

## What the self-host runner still needs

[Construction.required_tags](PsiConstructionSeparation.lean) recovers an
actual boundary call (tag 38) from the installed owner inventory and
a may-block declaration (tag 121) from the marked entry. For any row
limit and either value of the slot flag, `needs_service` proves that the
current self-host scan and neutral admission rule reject a projection
retaining these tags. `no_neutral_copy` shows that a successful neutral
publication cannot preserve this projection. This prevents counting a
different, effect-erased image as self-host coverage.

The real image had 62 nonzero obligations in 137,402 rows. Both neutral
checks refused those rows even with full capacity and the slot flag
cleared. They accepted an equal-length all-zero control. These are tests
of the two Lean decisions. The published tags come from the decoded
image, independently of a running self-host process.

The [Build command](https://github.com/CathedralOS/Omega/blob/4829b146a754f5d2c6e4407f8e30bce0464fe842/source/application/commands/build_command.omg#L737-L741)
and [source run command](https://github.com/CathedralOS/Omega/blob/4829b146a754f5d2c6e4407f8e30bce0464fe842/source/application/commands/run.omg#L508-L529)
both stop after preparing an explicit Build. The
[saved interpreter](https://github.com/CathedralOS/Omega/blob/4829b146a754f5d2c6e4407f8e30bce0464fe842/source/subsystems/interpreter/engine.omg#L5798)
also requires a synchronization-free module. A service-capable runner
will need positive installation evidence and a proof of each handler
transition while retaining the existing checks for neutral programs.

## Limits and remaining obligations

* The accepted source is the reviewed snapshot. The extractor recognizes
  explicit blocking syntax and the two marked import forms in that snapshot.
  It does not infer arbitrary effects or reimplement the full Omega parser.
  Digest equality is the checked condition. Identifying a digest with
  source bytes relies on the collision resistance of BLAKE3.
* The graph comparison proves the two projections, including all marked
  calls and the specialized tail transfers. It does not equate source
  branch predicates, computed values or complete traces. The safety proof
  instead quantifies over the installed model's allowed choices.
* The Rust host enforces ordinary serial admission. The independent Lean
  check qualifies an installation offline. Its premises include the
  [reviewed Rust cursor](PsiRustCursor.lean), the immutable inputs,
  and the existing [implementation and host contracts](PSISYNC-MANDATORY.md).
  The host must actually install the adapter selected by the reviewed
  Build. The remaining Rust code, adapter implementation, OS and deployment
  must implement those contracts. A successful arbitrary command is insufficient.
* The reviewed Linux console installation is required on both sides.
  The default provider package and native backends are outside this result.
  No provider fallback or policy relaxation is part of qualification.
* The [Omega-written CLI](https://github.com/CathedralOS/Omega/blob/4829b146a754f5d2c6e4407f8e30bce0464fe842/source/application/README.md)
  also limits saved input to 8 MiB, 512 machines and 8,192 blocks. The
  tested publication has 64,418,594 bytes, 665 machines and 25,316 blocks.
  Widening storage alone leaves the admission obligation above open.

## Checking the historical layouts

[Omega moved Construction](https://github.com/CathedralOS/Omega/pull/18309)
from `source/application/construction` to `bootstrap/omega/construction`.
The seven reviewed source files have the same digests in both layouts,
including the [last tree before retirement](https://github.com/CathedralOS/Omega/tree/e3055ccf0319df128f8617c996c98c4dc70be989/bootstrap/omega/construction).
The workload checker reads the product from the parsed Build before
choosing the SDK checks. It requires the Construction blocking graph
on both installations. Another product can request exactly the same
console services without qualifying as Construction.

The mandatory source check looks for exactly one of the two repository
locations. An explicit workload at either location must retain the
Construction product. A copy elsewhere also triggers the review when its
Build selects `omega_construction`. The product name cannot authorize an
image. A move changes the external-local key, so republish and check
both launches in the new directory. Retaining the old publication while
moving its Build must fail the project owner comparison.

The host source review is independent of this move. Replaying the moved
application with a pinned compiler qualifies that pairing only.
A changed compiler, SDK or host still needs its own review.

## Reproduce

Use [Omega 4829b146](https://github.com/CathedralOS/Omega/commit/4829b146a754f5d2c6e4407f8e30bce0464fe842)
and its matching compiler. Run the mandatory checks in the normal SDK,
then [stage and authorize the console installation](examples/construction-host/README.md)
for the explicit workload. The workload measures admission with a one-unit
budget and requires matching direct and saved launches. A separate
`call-source=outside-build` identifies the local call grammar. It grants
no Construction coverage.

```bash
python3 verify_soundness.py --psi-mandatory "$OMEGA" "$OMEGA_BIN"
# After staging the console host
app=bootstrap/omega/construction
if ! test -f "$OMEGA/$app/main.omg"; then app=source/application/construction; fi
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" "$app/main.omg"
```

The reproducible baseline is the pinned release above. To check the
relocation separately, stage the pinned compiler inputs in a fresh
directory with just the later layout of Construction. Use a local Omega
Git checkout containing both revisions. The following commands export
only tracked files and leave the checkout untouched.

```bash
set -eu -o pipefail
repo="$OMEGA"
stage=$(mktemp -d)
git -C "$repo" archive 4829b146a754f5d2c6e4407f8e30bce0464fe842 \
    source source-rust samples | tar -x -C "$stage" --exclude=source/application/construction
git -C "$repo" archive e3055ccf0319df128f8617c996c98c4dc70be989 \
    bootstrap/omega/construction tests/bootstrap/construction/authored_packets | tar -x -C "$stage"
test ! -e "$stage/source/application/construction"
export OMEGA="$stage"
```

Run the mandatory checks and stage the reviewed console installation for
that directory before requesting the paired workload. A checkout with
neither application must fail the fixture check. Do not substitute the
hosted CLI for a missing fixture.

The mandatory command checks the marker grammar, the real source inventory
and a changed file. The explicit workload also runs
[publication controls](PsiConstructionCheck.lean) for redirected calls,
dropped markers, displaced service operations and corrupt cyclic jumps.
Only a successful paired workload may report
`construction-waits=checked direct+saved console-selector=checked`.

To exercise the application without the one-unit limit, retain the reviewed
host variables and run the following from the Omega checkout. The packet is
generated by the application's own fixture writer.

```bash
set -eu
out=$(mktemp -d)
app=bootstrap/omega/construction
packets=tests/bootstrap/construction/authored_packets
if ! test -f "$app/main.omg"; then
  app=source/application/construction
  packets="$app/tests/authored_packets"
fi
printf '%s\n' valid_authored_build |
  "$OMEGA_BIN" run --target linux_x86_64 "$packets/build.omg" > "$out/input"
"$OMEGA_BIN" build --emit-psi "$out/app.psi" --target linux_x86_64 "$app/build.omg" </dev/null
for mode in direct saved; do
  input="$app/build.omg"
  if test "$mode" = saved; then input="$out/app.psi"; fi
  mkdir "$out/$mode"
  TMPDIR="$out/$mode" "$OMEGA_BIN" run --keep --target linux_x86_64 "$input" \
    < "$out/input" > "$out/$mode.tape"
  cmp "$out/app.psi" "$out/$mode"/omega-run-*/program.oterm
done
cmp "$out/direct.tape" "$out/saved.tape"
sha256sum "$out/input" "$out/direct.tape"
```

On Linux x86-64 the 354-byte input had SHA-256
`ded9c808f39be7afc255e1c4748a1e6c3e3346cb1f5c9311bbd5513ad6c7bc9f`.
Both ordinary runs returned successfully and produced the same 49-byte
tape with SHA-256
`6aa5189a41883f3d5cdbbfbb737ce39fbb4d7c899a8dcaca49c291e64f1b4ad8`.
The independent replay checked 137,402 rows in both captures. These
observations establish that the checked profile has real executions.
The theorem is independent of this input and its output.

The same six files and Build were also compiled in another directory.
The new publication had the same instruction projection and SHA-256
`74366e0110116d18621e857325a561d5f5273080b9d8b22ae9aae6ba59cdba04`.
It failed service preflight against the original directory with
`wrong project owner`. Its own Build, instructions, provider inventory
and direct and saved installations passed. The two checks used different
external project keys. A reviewer should expect a fresh local build to
have its own key and publication hash.
