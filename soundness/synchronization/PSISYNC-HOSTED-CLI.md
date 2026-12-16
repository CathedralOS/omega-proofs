# Hosted Omega CLI and internal deadlock

The target is the ordinary [Omega CLI](https://github.com/CathedralOS/Omega/tree/d508a8d1b3004b3bb06f94577ac4ce3a8d672e26/source/application)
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
| `product.omg` | The product is `omega`. Preserve all 53 path dependencies in order, 13 service requests, six target selections and six bindings to `entry_start`. |
| `main.omg` | Every one of the eleven distinct entry services was requested. Preserve the blocking call to `app::run`. |
| `host_target.omg` | Each selected type has its exact body returning a distinct named profile constant. |

[CliBuild.changed](PsiCliBuild.lean) excludes any different input after
one matched. Even a formatting change requires a fresh review. The check
does not read the transitive dependency bodies, resolve the constants,
verify Build evaluation, infer all blocking calls or inspect an installed
provider. It grants no service.

The reviewed product includes the [package manager moves](https://github.com/CathedralOS/Omega/pull/18442),
the [CLI moves](https://github.com/CathedralOS/Omega/pull/18454),
the [compiler directory rename](https://github.com/CathedralOS/Omega/pull/18450)
and the relocated [declarations](https://github.com/CathedralOS/Omega/pull/18472),
[wire codecs](https://github.com/CathedralOS/Omega/pull/18475) and
[Build inputs](https://github.com/CathedralOS/Omega/pull/18479).
The [controls](PsiCliBuildCheck.lean) reject each of the 20 former
paths individually and three earlier product layouts, even though
the requested services agree.

The [argument cursor](PSISYNC-ARGUMENTS.md) has a separate leaf-lock
proof. The [two Linux service reviews](PSISYNC-CLI-PROVIDERS.md) cover
direct Rust Psi snapshots for indexed arguments and one diagnostic.
The explicit workload preflight checks the adapter sources against
the selected SDK. The CLI requests more services and has a different
machine graph. Neither snapshot authorizes it.

The [page ledger](PSISYNC-PAGES.md) has a separate lock-order proof.
The explicit preflight checks the Linux page adapter and accounting
sources. The ordinary page-only probe runs. The CLI also initializes
and retires byte runs, whose installation remains unverified.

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
revision. The argument and stderr source reviews pass. The [host review](PSISYNC-MANDATORY.sha256)
reports `changed=28 unavailable=36` across 210 files. The first
change is in `host_imports.rs`. The old `psi-to-native/driver/driver.rs`
is the first unavailable path. A renamed file cannot replace a reviewed
input, even if its contents have stayed the same. The check refuses
before compilation and execution. No reviewed hash has been replaced. Even with a matching host, the workload checker
refuses a matching CLI product before publication, including a relocated
copy. The original location cannot fall back to a different product.

Next, link the interpreted Build result to the real Psi installation.
Account for all requested services and the exact selected implementations,
then check the complete blocking graph and invocation semantics on both
launches. The [execution family inventory](PSISYNC-MANDATORY.md) tracks
input checks separately from the end-to-end compiler theorem.
