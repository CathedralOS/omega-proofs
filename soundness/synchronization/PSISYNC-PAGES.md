# Page allocation in the hosted CLI

The [CLI file reader](https://github.com/CathedralOS/Omega/blob/b017245f305d538bd666522140229981902c9b1a/source/application/read_file.omg)
uses `VirtualMemoryHost::try_allocate` and `deallocate` around a live byte
run. On Linux x86-64 the selected provider uses syscall numbers 9 and 11.
The Rust Psi adapter **emulates** those operations with an allocation
ledger. This review does not concern native memory mapping.

## Which locks can wait for which other locks?

[PageLedger](PsiPageLedger.lean) assigns a rank to each mutex. Keys can
alias within a class. The allocation ledger has rank 3, backing bytes
rank 2, the shared sponsor rank 1 and invocation usage rank 0. Every
acquisition must have lower rank than **every** lock the worker holds.

| Path | Permitted acquisition order |
| --- | --- |
| Allocate | Ledger, then optionally sponsor and invocation. Drop both accounting guards before reserving the buffer. |
| Failed buffer reservation | Retain the ledger. Dropping the lease can acquire the accounting pair a second time. |
| Release | Hold the ledger while retiring the backing. Drop its guard before shrinking the lease through the same accounting pair. |
| Resolve storage | Ledger, then backing to read the length. |
| Separate accounting, backing access or charge inquiry | Sponsor then invocation, backing alone or ledger alone. |

`PageLedger.admitted` passes the [worker verifier](Workers.lean) for any
finite number of workers and any finite list of these calls per worker.
There is no fixed operation count. `no_closed_wait` excludes a blocked
subset in every reachable state. `progress` provides an enabled step
whenever work remains. For one worker, `serial` covers every branch,
including a failed reservation and cleanup, by decreasing the remaining
lock program. `dispatch` gives the synchronous row contract for a normal
return or a host rejection. Contention never creates a new error.
These results concern the lock operations. They do not bound the time to
allocate or zero a buffer, guarantee OS progress or establish fairness.

[PageInstallation](PsiPageInstallation.lean) connects the checked CLI
request to both SDK selectors and the Rust adapter. The explicit
[workload check](PSISYNC-HOSTED-CLI.md) uses the selected SDK, the 18
shared argument inputs and nine additional source stamps. It checks the
ABI guard, bind before recording the installed class, allocation and
storage paths, both accounting acquisition sequences and lease release.
[Negative controls](PsiArgumentCheck.lean) exercise target and syscall
mismatches, simultaneous SDK and adapter swaps, removal of binding,
reversed lock order during reserve or refund, and a stamp-only change.

## Scope and trust

* The check relies on source reads, BLAKE3 collision resistance and the
  correspondence between reviewed source and binary. It neither derives
  Rust semantics from text nor authorizes a provider. The assumption
  relating the adapter to its lock program includes guard lifetimes on
  errors and unwinding, distinct mutex classes, and no hidden acquisition
  or callback into Omega. Other users of shared locks must follow the
  same model. A host allocator, zero-fill, scalar work or panic handler
  that waits for an internal Omega worker falls outside this contract.
* The result is conditional on the specified adapter winning ABI
  admission and installation. A recorded synchronous fact alone cannot
  establish this. No other syscall, target or arbitrary storage resolver
  is included. The [buffer profile](PSISYNC-CLI-PROVIDERS.md)
  separately checks the four sealed byte operations and the installed
  resolver. The ordinary type and lifetime checks remain trusted.
* The unchanged host manifest and full CLI admission still refuse this
  checkout. The service review grants no receiver authority.

## Reproduce the distinction

Use the [same checkout and compiler](PSISYNC-CLI-PROVIDERS.md#reproduce-from-ordinary-rust-launches)
as the argument and diagnostic checks. Run from the proof repository
with absolute `OMEGA` and `OMEGA_BIN` paths. The explicit workload command
prints the positive source review before refusing the unreviewed host.

```sh
export OMEGA_LIBRARY_ROOT="$OMEGA/source/library"
python3 -B verify_soundness.py --synchronization
python3 -B verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" source/application/main.omg
```

The following test uses the actual six-target Build from
[the buffer fixture](https://github.com/CathedralOS/Omega/blob/b017245f305d538bd666522140229981902c9b1a/source-rust/application/tests/runtime/system/prism_runtime_io.rs).
It removes the byte-run operations from the test body only.

```bash
set -eu
export OMEGA_LIBRARY_ROOT="$OMEGA/source/library"
stage=$(mktemp -d)
mkdir -p "$stage/run"
fixture="$OMEGA/source-rust/application/tests/runtime/system/prism_runtime_io.rs"
sed -n '/^fn saved_run_field_survives_an_element_write_and_whole_owner_move()/,/^    let saved =/p' "$fixture" |
  sed -n '/fs::write(project.join("build.omg")/,/^"#).unwrap();/ { /^"#).unwrap();/d; s/^.*r#"//; p; }' > "$stage/build.omg"
cat > "$stage/main.omg" <<'OMG'
use {system}/virtual_memory.omg as vm;

machine entry_start()
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    transition |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { extent } -> {
            |vm|::VirtualMemoryHost::deallocate(move extent);
        },
        |vm|::VirtualMemoryResult::Failed { .. } -> {}
    }
}
OMG
(
  cd "$stage"
  "$OMEGA_BIN" build --emit-psi page.psi --target linux_x86_64 build.omg </dev/null
  "$OMEGA_BIN" psi inspect --artifact page.psi > page.inspect
  export TMPDIR="$PWD/run" TMP="$PWD/run" TEMP="$PWD/run"
  "$OMEGA_BIN" run --keep --target linux_x86_64 build.omg </dev/null
  cmp page.psi run/*/program.oterm
)
python3 -B verify_soundness.py --psi-dispatch "$stage/page.inspect" "$stage"/run/*/psi.dispatch \
  1 "$stage/page.psi" "$stage"/run/*/program.oterm
```

The ordinary direct probe ran and the installation comparison reported
1,554 rows. This command checks dispatch, entry and image equality.
It does not establish the origin of boundary declarations from executable
bytes. The stronger control check still refuses the image. A saved
launch without receiver approval lacks both methods and fails before
dispatch.

The full buffer fixture originally stopped at machine 15, tag 38,
fact 253. After [Omega #18597](https://github.com/CathedralOS/Omega/pull/18597),
the four interpreter-owned byte operations require a matching sealed
contract and the very same resolver installed by the host. A live
unbound import still fails. Use the [four service checks](PSISYNC-CLI-PROVIDERS.md)
for this 1,652-row program. The smaller page-only example above is a
separate dispatch regression.
