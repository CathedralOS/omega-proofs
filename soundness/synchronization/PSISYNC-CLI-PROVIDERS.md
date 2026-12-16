# Four Linux CLI service installations

A retained Rust Psi launch can be checked against a second publication,
the Build, the selected SDK and a fixed Linux x86-64 provider policy.
The unit of this result is **one service program**. These four
programs exercise parts of the [hosted CLI](PSISYNC-HOSTED-CLI.md).
The checker cannot issue a package lock, install a provider or launch a guest.

| Service application | Machines | Report rows | Installed table entries | Permitted host slots |
| --- | ---: | ---: | ---: | --- |
| `indexed_arguments` | 90 | 1,791 | 9 | 6 openat, 7 close, 9 read |
| `errors` | 75 | 1,152 | 3 | 5 write |
| `metadata_query` | 538 | 5,452 | 74 | 125 newfstatat |
| `round_trip` | 130 | 1,652 | 15 | 15 mmap, 16 munmap |

At the [tested revision](https://github.com/CathedralOS/Omega/commit/9092c6baffdd484a5bb38321531f96a78cb51150),
all four Linux x86-64 programs launched both directly and from an
authorized saved image. Each pair matched the independently published
bytes. Count each program once across both installations. Together the
four have 833 machines, 10,047 synchronization report rows and 101
binding entries. This revision changes the bundled SDK commitments.
The catalog checks use the new package and method identities. All four
images built with the [previous compiler](https://github.com/CathedralOS/Omega/commit/ffda97a686e16167451d9b3fd59805f748cc5ad1)
failed the new review, even with identical Build and main sources,
projected rows and control. The receiver must review its host
installation independently of the guest.

Unbound entries are included in the table sizes. The last two page
operations use the interpreter's allocation ledger.

The first Build offers three implementations of `read_argument`.
The selected one must be machine 3. Machines 2 and 4 must remain
unreachable, even by direct calls. The diagnostic Build offers four
methods. Only `write_line` on machine 2 and the descriptor write may
be active. The slice write is declared but must stay unbound. Missing
slots, extra grants and different candidates fail the comparison.

## What the proof covers

For arguments and stderr, [CliWire.exact](PsiCliWire.lean) reads the
PSIART v4 and PSITERM 325 service catalog and the control of every machine from byte zero.
It compares the literal Build, the package key derived from the canonical
project directory, role hierarchy, declarations, exact method commitments,
provider selections, candidate custody, signature refinements, call graph
and instruction positions. It checks the descriptor and both transfer
bounds on the two Linux stderr methods. The byte-array reader for argument
references is separate from the existing word-array reader. A guarded
crash consumes a predicate table and has no successor. Arithmetic in
predicates is parsed for framing only.

[CliProvider.review](PsiCliProvider.lean) narrows a mandatory certificate
and control ticket. It checks the actual retained image against the
independent publication byte for byte, its 66-byte identity record, the
machine directory, the installed bindings and the live set. The target
comes from the reviewer. The executable cannot grant its own imports.

For every permitted VM run, `CliProvider.all_runs` rules out bad code,
internal wait and reentry. For the current PC and every saved return PC,
every accepted lazy translation must implement the operation read from
the installed image with the specified binding. The retained VM record
witnesses one translation. No observed trace restricts the theorem.
`CliProvider.host_call` connects reachable host slots to the
[private serial argument cursor](PSISYNC-ARGUMENTS.md) or the existing
descriptor contract. The latter permits an external wait of unlimited
duration. There is no termination, fairness or starvation guarantee.

[CliInstallation.exact](PsiCliInstallation.lean) checks the existing 18
argument inputs and six additional files. It includes the CLI diagnostic
call, the selected system library, syscall 1, the adapter binding after ABI
validation, and the distinction between a modeled stream and a reused file
descriptor. The explicit CLI workload preflight runs this review. It still
requires the full reviewed host before workload admission.

### Storage and metadata

[StorageWire.exact](PsiStorageWire.lean) covers two more literal Builds.
The reader checks the 325/143 semantic version, local package key,
identity table, scalar domain, proof scope and every declared boundary.
It pins fixed-size sections for the reviewed type and service tables,
ABI and schemas by length and BLAKE3. It parses and authenticates
provider selections, every candidate and the contract tables. It reads
each machine body, including dormant code, and compares the instructions
with the invocation directory, the proof graph and the control report.
No report supplies a byte offset.

The project directory affects ownership. Only the exact project key
is substituted in identity names. Original occurrences of the reserved
marker fail. The four specialized Run declarations repeat a local
commitment and a template commitment. The reader compares those fields
with the proof scope and the service commitment before excluding the
directory-dependent bytes from the fixed catalog digest. It checks the
type arguments and operation tags separately. This does not derive a
source contract from its digest. Different service layouts require a
new review.

[StorageProvider.all_runs](PsiStorageProvider.lean) and the two earlier
profiles use [one proof](PsiProviderSafety.lean) for all modeled schedules.
The two new policies require the exact table and forbid every unselected
candidate on the current stack, including saved PCs.

| Profile | Active local provider bindings | Other live calls |
| --- | --- | --- |
| Metadata | 14 → 15, 51 → 52, 60 → 61, 88 → 89 | Slot 125 uses Linux x86-64 syscall 262 under the external descriptor contract. |
| Buffer | 1 → 5, 3 → 7, 4 → 14 | Slots 5–8 initialize, retire, borrow shared and borrow mutable bytes. Slots 15–16 allocate and release pages. |

[StorageInstallation](PsiStorageInstallation.lean) extends the source
review to the metadata route, sealed operations and installed resolver.
It checks 46 distinct inputs across all four service reviews, in addition
to the four CLI Build files. An absent provider fact alone confers no
authority. For local byte operations the host checks the sealed contract,
the identity of the installed storage resolver and the absence of
competing bindings or providers. The source review follows the live
binding visitor from the serial host through its synchronous adapter
list and the check for unbound external completions. There is no new
serial effect class.
[StorageProvider.host_call](PsiStorageProvider.lean) applies the existing
[ledger proof](PSISYNC-PAGES.md) to serial storage outcomes. The metadata
call can remain outside the program indefinitely.

### Trust boundary

* The Build identifies a product and local project. The proof does not
  derive the content of `main.omg` or the entire interpreted CLI Build
  from that key. The independent publication and reviewed checkout are
  trusted inputs. The binary must correspond to the reviewed sources.
* Source stamps rely on the host file reads and BLAKE3 collision resistance.
  The structural checks are review aids. Rust, the ordinary semantic and
  ABI checkers, the snapshot producer and the runtime must implement their
  modeled behavior. In particular the recorded dispatch class alone does
  not establish the identity of a Rust function. The control reader does
  not prove arbitrary scalar computations or data layouts.
* The argument provider has a private cursor and immutable payload.
  Its [host assumptions](PSISYNC-ARGUMENTS.md) still apply.
  The stream provider must preserve descriptor 2 as stderr throughout
  the invocation. Closing and reassigning it can send the same syscall to
  a filesystem adapter. That case needs an independent contract.
  The host must honor descriptor predicates, provide non-reentrant output,
  and ensure allocation, stream locks and external I/O never depend on
  another internal Omega worker. An external write need never return.

## Reproduce from ordinary Rust launches

Use the [reviewed Omega revision](https://github.com/CathedralOS/Omega/tree/9092c6baffdd484a5bb38321531f96a78cb51150)
and an absolute path to the compiler built from it. The inspector and program
must use the same wire revision. Keep the original project paths for
verification. Copying the files to a new project changes the owner.

Run the following in Bash from the proof repository. Use a fresh shell
without any host lock or pin for these direct launches.

```bash
set -eu
export OMEGA_LIBRARY_ROOT="$OMEGA/source/library"
stage=$(mktemp -d)
fixtures="$OMEGA/source-rust/application/tests/fixtures/arguments/run"
mkdir -p "$stage/args/run" "$stage/err/run"
cp "$fixtures/posix_bytes_and_chunks/build.omg" "$stage/args/"
cp "$fixtures/windows_indexed/main.omg" "$stage/args/"
cat >"$stage/err/build.omg" <<'OMG'
use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "errors" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 1] = [Build::service::<|process|::StandardError>(plan)];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
OMG
cat >"$stage/err/main.omg" <<'OMG'
use {system}/stderr.omg as err;
use {omega}/language/core/authority/process_authority.omg as process;

machine main() reaches |process|::StandardError {
    |err|::ErrorConsole::write_line("Omega diagnostic");
}
OMG
mkdir -p "$stage/buffer/run" "$stage/metadata/run"
fixture="$OMEGA/source-rust/application/tests/runtime/system/prism_runtime_io.rs"
for file in build main; do
  sed -n '/^fn saved_run_field_survives_an_element_write_and_whole_owner_move()/,/^    let saved =/p' "$fixture" |
    sed -n '/fs::write(project.join("'"$file"'.omg")/,/^"#).unwrap();/ { /^"#).unwrap();/d; s/^.*r#"//; p; }' > "$stage/buffer/$file.omg"
done
cat >"$stage/metadata/build.omg" <<'OMG'
use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "metadata_query" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|auth|::FilesystemMetadataQuery>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
}
OMG
cat >"$stage/metadata/main.omg" <<'OMG'
use {omega}/language/core/authority/filesystem_authority.omg as auth;
use {omega}/language/core/collections/byte_observation.omg as bytes;
use {system}/filesystem.omg as fs;
use {system}/filesystem_host.omg as paths;

machine entry_start()
    reaches |auth|::FilesystemMetadataQuery
    blocks?
    terminates?
{
    let path: @[u8] = "main.omg";
    transition |bytes|::no_nul(path) {
        false -> {},
        true -> { _ = blocks? query_metadata(path); }
    }
}

machine query_metadata(
    path: @[u8]
) -> |fs|::MetadataResult
    reaches |auth|::FilesystemMetadataQuery
    blocks?
    terminates?
    requires |bytes|::no_nul(path)
{
    blocks? |fs|::Filesystem::symlink_metadata(path as + |paths|::Path)
}
OMG
capture_psi_service() (
    name=$1
    cd "$stage/$name"
    shift
    "$OMEGA_BIN" build --emit-psi ../"$name.psi" --target linux_x86_64 build.omg </dev/null
    "$OMEGA_BIN" psi inspect --artifact ../"$name.psi" >../"$name.inspect"
    export TMPDIR="$PWD/run" TMP="$PWD/run" TEMP="$PWD/run"
    "$OMEGA_BIN" run --keep --target linux_x86_64 build.omg "$@" </dev/null
    cmp ../"$name.psi" run/*/program.oterm
)
capture_psi_service args -- 'notes draft' '' 'a"b' 'trail \' 'é😀'
capture_psi_service err
capture_psi_service buffer
capture_psi_service metadata
printf 'Omega diagnostic\n' | cmp - "$stage"/err/run/*/terminal.stderr
python3 -B verify_soundness.py --psi-dispatch --cli-provider "$OMEGA" linux_x86_64 \
  "$stage/args/build.omg" "$stage/args.psi" "$stage/args.inspect" "$stage"/args/run/* \
  "$stage/err/build.omg" "$stage/err.psi" "$stage/err.inspect" "$stage"/err/run/* \
  "$stage/buffer/build.omg" "$stage/buffer.psi" "$stage/buffer.inspect" "$stage"/buffer/run/* \
  "$stage/metadata/build.omg" "$stage/metadata.psi" "$stage/metadata.inspect" "$stage"/metadata/run/*
```

Each result must include `provider-review=checked execution=unverified`.
The [negative controls](PsiCliProviderCheck.lean) exercise the readers
before manifest checks. The first two images each reject 13 provider
substitutions. The buffer rejects nine catalog edits, including four
sealed-operation changes. Metadata rejects six. Each program also rejects
four project or code edits. The controls never furnish admission evidence.

## Saved launches

All four saved images exited successfully with just the guest image in
the working directory and no SDK at the selected path. The argument
probe received the same five arguments and stderr wrote the same bytes.
The checker compared the two installations for each program.

All 32 negative launches exited with status 200 before dispatch. Each
image was tried without configuration, with either variable missing,
with a short pin, with a stale pin, with an invalid lock and matching
pin, with a relative path and with one extra byte in the approved lock.
No failed run produced a dispatch table or receiver record. The offline
comparison also rejected an exchanged guest, a receipt from a different
successful launch under the same lock, an altered lock and a wrong pin.

The consumer is a separate application. Its package manager reviews
`system` for four service requests. The guest supplies **only its image**.
One lock can authorize several programs, but the reviewer still checks
the exact guest table for each. The host must select the lock and pin
independently. A receipt or a digest supplied by the guest conveys no
authority.

[CallbackReview](PsiCallbackReview.lean) separates review of an entryless
inventory from permission to execute it. The registration check accounts
for both sides of every asynchronous binding by machine, operation and
binder position. It checks the inbound declaration, corresponding
candidate and unique body. During package review only the declared ABI
policy roots on the original in-memory module can use the separate
evaluation rule. Their complete direct-call closure must exclude callback
bodies, registrars, blocking actions, indirect transfers and cleanup
calls. The Linux inventory had 12 registrations and 26 policy roots
reaching 379 machines. Either registration evidence or a binder keeps
tag 152 active for ordinary execution. The review decision cannot issue
invocation code or reopen a raw SDK inventory as an executable. An application root still uses ordinary publication.

[Receiver.exact](PsiReceiver.lean) checks equality of the image, identity,
dispatch and VM files, the BLAKE3 digest of the selected lock and all
98 bytes of `psi.receiver`. The first 66 bytes are the identity record.
The last 32 are the pin used to recover the host installation.
`Receiver.transfer` transports a fact about the direct snapshot to
the saved one. It assumes the acquisition and provenance of the files.
Rust must implement the abstract inventory and call graph, validate the
lock and install only its approved bindings. The
[source controls](PsiSelfPublicationCheck.lean) detect changes to these
routes. They do not prove the Rust implementation or the contents of a
host-approved lock. The audit does not use an execution trace.

[CliLock.check](PsiCliLock.lean) adds a mandatory comparison to the paired
audit. It frames the Linux application lock and reads the Product
`native_bindings_v1` records. Build records, source text and decisions
cannot grant an import. It matches the complete executable callable and
service schema against one approved row, and checks the package, module,
adapter and syscall. It rejects duplicate names and treats ELF locators
as a separate variant. `at_site` applies the result to the slot actions
proved for every current and suspended PC. Sealed byte-run operations
remain local. The receipt, pin, image and installation are checked in the
same invocation. The receiver still owns package recovery and policy
decisions, including the opaque evaluation and preparation metadata.

The four pairs contain seven external slots and 10,047 synchronization
rows. The [controls](PsiCliLockCheck.lean) reject 414 lock and adapter
cases, including equal-number swaps, plus 12 changes to a dispatch with
a repeated slot in a dormant body. This replay grants no execution
authority to a CLI application.

### Prepare an independent receiver

Continue the direct recipe above. Keep these files under host control.
This test receiver reuses the buffer entry as its own application body.
The Build is separate from every guest and explicitly requests all
four services. The package review itself is broader. On this revision
it listed 83 native bindings and 12 capability declarations for the
bundled SDK. Keep the test lock private to this disposable receiver.
It is unsuitable as a general deployment policy. Run only the four
previously checked images.

```bash
mkdir "$stage/host"
cp "$stage/buffer/main.omg" "$stage/host/"
cat >"$stage/host/build.omg" <<'OMG'
use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory.omg as vm;
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/authority/filesystem_authority.omg as fs;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "psi_receiver" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|vm|::OsPageMemory>(builder),
        Build::service::<|process|::ProcessArguments>(builder),
        Build::service::<|process|::StandardError>(builder),
        Build::service::<|fs|::FilesystemMetadataQuery>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
}
OMG
(
    cd "$stage/host"
    "$OMEGA_BIN" packages update --project . --target linux_x86_64 --offline \
        --build-input build.omg --build-input main.omg </dev/null
)
```

If the package manager returns 3, stop and review its findings in
`build/package-manager/review-linux_x86_64.txt`. Decide each pending
item independently. Resume the same proposal from the host directory
using `"$OMEGA_BIN" packages update --project . --offline --resume`.
Proceed only with an approved lock. Keep the approved pin under the
receiver's control before processing any guest. The example uses
`b3sum` to compute the pin from that specific approved file.

```bash
lock="$stage/host/omega.lock"
pin=$(b3sum --no-names "$lock")
launch_saved() (
    name=$1
    shift
    cd "$stage/$name"
    mkdir receiver saved
    cp "../$name.psi" receiver/product.psi
    export OMEGA_HOST_PACKAGE_LOCK="$lock" OMEGA_HOST_PACKAGE_LOCK_BLAKE3="$pin"
    export TMPDIR="$PWD/saved" TEMP="$PWD/saved" TMP="$PWD/saved"
    cd receiver
    export OMEGA_LIBRARY_ROOT="$PWD/absent-sdk"
    "$OMEGA_BIN" run --keep --target linux_x86_64 product.psi "$@" </dev/null
)
launch_saved args -- 'notes draft' '' 'a"b' 'trail \' 'é😀'
launch_saved err
launch_saved buffer
launch_saved metadata
printf 'Omega diagnostic\n' | cmp - "$stage"/err/saved/*/terminal.stderr
(
    set --
    for name in args err buffer metadata; do
        set -- "$@" "$stage/$name/build.omg" "$stage/$name.psi" \
            "$stage/$name.inspect" "$stage/$name"/run/* "$stage/$name"/saved/* "$lock" "$pin"
    done
    python3 -B verify_soundness.py --psi-dispatch --cli-receiver "$OMEGA" linux_x86_64 "$@"
)
```

Each service must report `receiver-lock=matched direct-saved=identical`
and `provider-review=checked execution=unverified`. A matching pair
does not certify the full hosted CLI or the self-hosted compiler.
