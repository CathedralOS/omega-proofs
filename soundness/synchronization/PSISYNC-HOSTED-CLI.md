# Hosted Omega CLI and internal deadlock

The target is the ordinary [Omega CLI](https://github.com/CathedralOS/Omega/tree/0c06361852289de8c48bc051a4701c37a369c587/source/application)
built by each compiler. **Neither compiler has qualified this workload.**
[Construction](PSISYNC-CONSTRUCTION.md) remains a separate historical
regression. Its Linux console certificate cannot authorize the CLI.

A compiler earns coverage when it builds the program normally and both
direct and saved Psi launches must check the same executable, entry,
dependencies and installed providers before the first step. Every permitted
execution must refine the proved model, including blocked states. The
theorem must exclude internal deadlock under explicit host assumptions.
Successful runs alone count only as working launches.

## What the checker knows

[CliBuild.exact](PsiCliBuild.lean) checks the exact bytes of four regular
files against a single set of declarations. The checker never evaluates
the Build or follows a file name from it.

| File | Obligation |
| --- | --- |
| `build.omg` | The interpreted Build selects `product.omg` after adding the bundled system dependency. |
| `product.omg` | The product is `omega`. Preserve all 49 path dependencies in order, 13 system service requests, five filesystem dependency permissions, six target selections and six bindings to `entry_start`. |
| `main.omg` | Every one of the eleven distinct entry services was requested. Preserve the blocking call to `app::run`. |
| `project_build/host_target.omg` | Each selected type has its exact body returning a distinct named profile constant. |

[CliBuild.changed](PsiCliBuild.lean) excludes any different input after
one matched. Even a formatting change requires a fresh review. The check
does not read the transitive dependency bodies, resolve the constants,
verify Build evaluation, infer all blocking calls or inspect an installed
provider. It grants no service.

The reviewed product uses the relocated CLI packages, wire codecs,
type records and package capture code. The filesystem dependency
requests five specific permissions also declared by the entry. The [controls](PsiCliBuildCheck.lean)
reject individual former paths, the old host import and three earlier
layouts even when the requested services agree.

[Four Linux service programs](PSISYNC-CLI-PROVIDERS.md) have matching
direct and authorized saved installations under the Rust compiler.
All four pairs passed the independent provider check. They exercise
indexed arguments, stderr, metadata queries and a page-backed byte
buffer. They share a proof for every modeled schedule. The
[argument cursor](PSISYNC-ARGUMENTS.md) and
[page ledger](PSISYNC-PAGES.md) retain separate lock proofs. The
full application requests more services and has its own machine graph.
No execution family gains end-to-end coverage from these service tests.

[CliBuild.insufficient](PsiCliAdmission.lean) proves that **every**
currently accepted `ServiceAdmission.check` plan omits nine services
declared by this entry. They are `ProcessArguments`, `StandardError`,
`FilesystemContentRead`, `FilesystemContentWrite`, `FilesystemMetadataQuery`,
`FilesystemMetadataMutation`, `FilesystemNamespaceMutation`,
`DirectoryEnumeration` and `OsPageMemory`. A smaller console profile
cannot discharge these obligations. The product also requests
`StandardInput` and `TimeHost` outside the entry list. The
[service plan](PsiCliPlan.lean) keeps those two requests outside the entry's permissions.

## Service contract and limits

[CliServices.coverage](PsiCliServices.lean) accounts for the nine missing
names using 32 Linux x86-64 methods. They comprise three argument calls,
one stderr write, two page calls and 26 filesystem calls. Some have
multiple permissions. Others, including both close operations and file
locking, declare none. A method with no declared permission can still
wait. The [source check](PsiCliServicesCheck.lean) compares the SDK's
filesystem declarations and bindings with 24 Rust filesystem operations
and two descriptor operations. It checks the provider selections,
the argument, page and stream declarations, the time methods and the
exit primitive. It exercises 39 source edits and 19 invalid plans.

The model distinguishes ownership of an open file description from
ownership of a descriptor number. For every set of other holders,
an exclusive nonblocking request with flag 6 conflicts exactly when a
different description holds a lock. The modeled conflict returns
`WouldBlock`. The package recovery branch rechecks the lease and file
identity, requires acquisition for `Locked`, and closes the descriptor
on failure. A successful close after contention can yield `Busy`.
The source checks follow flag 6 through the SDK wrappers. The plan
allows nonblocking shared and exclusive requests and unlock (5, 6, 8).
A blocking flag, unknown flag or absent operand fails. This does not
change the argument cursor's leaf mutex or prescribe contention failure
for any other service.

[CliPlan.exact](PsiCliPlan.lean) proves the partition of 13 requests and
11 entry permissions for the reviewed product. For any accepted list of
service sites it requires equal published and installed tables, unique
nonzero slots, the exact method, expected fact and completion bit, and
the correct stream descriptor where applicable. [CliPlan.all_runs](PsiCliPlan.lean)
excludes internal blocking and reentry in the serial model under the
[external descriptor contract](PsiSerialDispatch.lean). The environment
may wait outside indefinitely, but cannot call the guest or depend on
another guest worker. This establishes neither termination nor fairness.

[CliSlots](PsiCliSlots.lean) connects the two existing provider
checkers to the seven external slots of the four service programs.
It compares each complete table and checks the external projection in
the correct program scope. The sealed byte operations stay local.
Direct and authorized saved replay require this comparison in addition
to the existing image, roster, provider and code checks. The plan's
catalog of possible methods cannot enable an inactive probe slot.

The full CLI still needs independent extraction of its actual sites,
operands, descriptor provenance, aliases and provider implementations.
In particular, the plan checker takes the site list and installation as
inputs. Its synthetic controls do not demonstrate that these inputs
describe the full application. Source recognition and file pins are
review aids under a stable-checkout assumption. They do not prove Build
evaluation, the Rust or self-host implementation, atomic file reads or
the identity of a supplied compiler binary.

## Reproduce

Use the Omega revision linked above and a path to its compiler. Run the
following from the proof repository.

```sh
export OMEGA_LIBRARY_ROOT="$OMEGA/source/library"
python3 -B verify_soundness.py --synchronization
python3 -B verify_soundness.py --psi-source-measure "$OMEGA"
python3 -B verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" source/application/main.omg
```

The source survey reports declaration coverage separately from v6
certification. On the [earlier survey revision](https://github.com/CathedralOS/Omega/tree/7c294063900907e2149d6c1b5dc745dc8872cc38), v6 certified 0/1 applications,
0/392 program samples and 2/1,592 spec samples. None of those figures
give either production compiler credit for the CLI.

The explicit workload command **must exit nonzero** on this revision.
It checks the 46 provider source inputs, the service plan and storage
controls, both producers' source paths and the exact inventory before
refusing. The first nine names are the gap in the existing console
profile. They are covered in the new source catalog, but they still
need full executable evidence. The self-host checks include 24 dispatch
and wire edits, 22 request and row edits, 69 command and verdict edits,
17 provider edits, 48 publication edits and 30 additional edits to
scope, evidence handling and restrictions. The Rust receiver check
exercises 54 changes. These commands do not run the hosted CLI.

## Host review

[PSISYNC-CLI-HOST.tsv](PSISYNC-CLI-HOST.tsv) joins each one-based row
of the unchanged [Construction manifest](PSISYNC-MANDATORY.sha256) to
one current path. The four tab-separated columns give the original
ordinal (or `+` for support), review group, SHA-256 and current path.
[The checker](psi_cli_host.py) pins both lists, requires complete
ordered coverage and rejects duplicate paths, aliased files, missing
inputs or digest drift. It reads library inputs from the selected SDK.
It repeats the file check after the controls. The 62 support rows include the
two definitions of the byte sequence type and carrier. They do not enter
the denominator of 210.

Against [the previous revision](https://github.com/CathedralOS/Omega/tree/9092c6baffdd484a5bb38321531f96a78cb51150)
there were 125 identical paths, 8 unchanged moves and 77 changed inputs.
Rows 23, 88 and 90 changed since that inventory. The new distribution is
**123 unchanged, 7 identical moves, 80 reviewed changes, 0 pending**.
This covers all 77 original changes and the three new ones at the pinned
Omega revision. Later changes on Omega main require a fresh comparison.
Review records the scope of the source comparison. It does not extend
the compiler theorem to those files.

| Review | Rows | What was checked |
| --- | --- | --- |
| Imports and layout | 152, 155, 157, 159, 160, 162, 171, 179, 186, 193, 194, 201 | Compared the old and new bodies after import moves, comments and line wrapping. Every successor is pinned in full. |
| Removed helpers | 14, 57, 88, 90, 122 | Removal of the integer reader, caller recorder, standalone candidate record helpers, `project_arc_for_machines` and unused backing query. No new dispatch in these deltas. |
| Runtime provisions | 24 | Removal of the component error constructor. Provider and identity controls check the remaining admission path. |
| Target restrictions | 21, 23 | Unsupported architecture returns false or no realization. Interrupt settlement requires a native engine, exact boundary and operation. No new backend is admitted. |
| Receiver and publication | 4, 11, 104, 110 | Checked-program purpose, policy, retained identity and receiver pin through Rust publication and reopen. |
| Serial execution | 38, 109, 116, 121 | Separate hardware, publication and runtime policies, sealed byte-run class, installed storage identity and exclusion of competing providers. |
| Storage | 133, 140, 141, 143 | [Prefix equivalence and local access](PsiCliStorage.lean), resident hints on transfer, [15 source changes](PsiCliStorageCheck.lean). |
| Self-host publication | 151, 153, 154, 156, 158, 184, 189, 195, 203, 205, 206, 208 | [Build preparation, verdict, invocation ownership, request index, checked publication and fetch](PsiSelfPublicationCheck.lean). The explicit Build branch still refuses after preparation. |
| Evidence inspection | 187, 188, 196 | Parameter boundaries, ambiguity, exhaustion, seal counts, section bounds and comparison with re-encoded goals. The goal encoder is reviewed below. |
| Lowering and interpreter storage | 202, 204, 210 | [Field paths, borrow permissions, stored view owner, identity, overlap and copy depth](PsiCliPlaces.lean), checked against 37 changes to the lowerer, storage code and engine. |
| Package declarations | 163, 168, 172, 178, 192, 207 | [Restricted package grammar](psi_cli_packages.py), 122 source dependencies and 43 test registrations. |
| Test fixtures | 165, 166, 170, 174, 182, 198, 209 | Pinned test bodies and their use as test groups in the reviewed Builds. No inference about the tested backend's correctness. |
| Byte and evidence publication | 183, 185 | Access and multiplicity, mixed parameter order, target identity, crash ownership, integer goal formation and seal payload bounds. |
| Scalar inspection | 190, 197, 199 | Entry and original machine IDs, call targets and crash masks, selected graph, evidence owners and complete synchronization scan. |
| Structural operations | 200 | Case membership carries source, path and variant. Array construction carries ordered owned elements. The three lengths carry an access-qualified argument. Byte reads carry that argument, index, length and obligation. |
| Target selection | 12, 18, 164 | Exact Psi staging, separate Alpha product, screening before supplier binding, propagation of admission failures, native authorization before the stack/register split and allocator and emitter verdicts. |
| Native bridge | 167, 169, 173, 176 | Selected profile and entry, register and stack argument limits, operation ID and widths, rejection of unknown returns, scratch and liveness limits. |
| Wasm output | 175, 177, 180, 181 | Return space, memory32 address and alignment limits, memory/table/global type constraints, local and operation pools, section scan and original fingerprint. |

### Output review and proof boundary

[The source controls](PsiCliOutputCheck.lean) check 17 changed files
and 12 cross-references. The references include the Rust readers of the
carrier and operation seals, the self-hosted goal comparison and global
synchronization scan, and the wire declarations. The workload driver
checks the exact ordered list of file paths and 232 control results
against the pinned inventory. A missing review, different ordinal, or
partial count fails the check. String and declaration comparisons are
drift checks under the stable-checkout assumption. They do not prove
that either implementation parses arbitrary input correctly.

[The hosted model](PsiCliOutput.lean) proves the following properties.

* The restricted borrowed-view decoder accepts exactly the shape tag 4,
  carrier tag 1 and shared or mutable access byte 2 or 3, leaving the
  following bytes intact. No capacity word belongs to this carrier.
* An accepted obligation table has one zero for every retained operation
  in its original block. An ordinary read implies the historical strict
  check. A trapping integer in a successful read requires native mode,
  an explicit Trap route, a false empty-frame flag and a primitive from
  1 through 7. An absent frame does not establish an empty frame.
  Tags 66, 107, 112, 115, 147 and 151 are excluded, as are local record
  operations outside the scalar vocabulary.
* Both readers check the unfiltered synchronization rows, including
  unselected bodies. Neither the complete nor the retained rows can
  witness a blocked group. Only the strict branch proceeds to the
  existing output selector. Its selected rows inherit the same result.
* The Wasm writer's two capacity checks leave room for all five slots
  of the longest return sequence at every permitted index.

The model assumes faithful decoding of the same immutable artifact,
including all effects, obligation IDs, crash masks and links. A stored
fingerprint alone cannot justify an integer proof. The publisher binds
the module, machine, obligation and encoded payload. The Rust reader
checks the site, goal and seal integrity. The self-host reader compares
re-encoded integer goals, rejects seals on the unselected route and
keeps them outside the selected closure. The reviewed scalar profile
does not consume nonzero integer obligations. Neither native nor Wasm
execution coverage expands.

For a successful disjoint copy in the field model, different source
keys have different destination keys. The copied cell keeps its type
and opaque identity. Removing rows under the destination keeps every
source row and all siblings. The model assumes well-formed roots and
segments. It does not prove the entire heap representation or rollback
after a partially failed write. The source check requires the engine
to return malformed event 89 on a failed store. This supplies no
authorization to resume a failed operation.

A source artifact may still need providers. [Reopening](PsiReopen.lean)
does not install them. The [request index](PsiRequestIndex.lean) checks
which obligations correspond to boundary calls. It grants no permission
to handle a request.

Even with a matching host, the workload checker
refuses a matching CLI product before publication, including a relocated
copy. The original location cannot fall back to a different product.

Next, link the interpreted Build result to the real Psi installation.
Account for all requested services and the exact selected implementations,
then check the complete blocking graph and invocation semantics on both
launches. The [execution family inventory](PSISYNC-MANDATORY.md) tracks
input checks separately from the end-to-end compiler theorem.
