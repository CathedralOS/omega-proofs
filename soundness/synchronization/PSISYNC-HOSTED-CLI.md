# Hosted Omega CLI and internal deadlock

The target is the ordinary [Omega CLI](https://github.com/CathedralOS/Omega/tree/9092c6baffdd484a5bb38321531f96a78cb51150/source/application)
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
`StandardInput` and `TimeHost` outside the entry list. Their disposition
must be checked when binding the actual installation.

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

The explicit workload command prints `execution=unverified` and the
nine uncovered service names. **Expect a nonzero exit** on the linked
revision. The four provider source reviews and the self-host
[publication and dispatch checks](PSISYNC-MANDATORY.md#mandatory-local-source-publication)
run before reviewing the whole host. On this revision the checks
rejected 24 dispatch and wire changes, 22 request index and row changes,
69 command and verdict changes, 17 provider changes and 48 publication
changes. They do not run or certify the self-host compiler.

The separate
[host review](PSISYNC-MANDATORY.sha256) reports
`changed=26 unavailable=59` across 210 files. The first changed file
is `source-rust/application/src/execution/retained_artifacts.rs`.
The first unavailable file is `source-rust/application/src/commands/inspect.rs`.
125 paths and digests still match. Comparing the two Git trees with
`git diff -M20% --name-status` finds a candidate successor for each
unavailable file. Eight retain the same bytes and 51 have edits.
These are leads for source review. A rename never supplies authority.
The full host manifest has not been repinned. The check refuses before
compilation and execution. A source artifact may still need providers.
[Reopening](PsiReopen.lean) it does not install them. The
[request index](PsiRequestIndex.lean) checks which obligations correspond
to boundary calls. It grants no permission to handle a request.

Even with a matching host, the workload checker
refuses a matching CLI product before publication, including a relocated
copy. The original location cannot fall back to a different product.

Next, link the interpreted Build result to the real Psi installation.
Account for all requested services and the exact selected implementations,
then check the complete blocking graph and invocation semantics on both
launches. The [execution family inventory](PSISYNC-MANDATORY.md) tracks
input checks separately from the end-to-end compiler theorem.
