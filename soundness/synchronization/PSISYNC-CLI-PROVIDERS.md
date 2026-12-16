# Four Linux CLI service installations

A retained Rust Psi launch can now be checked against a second publication,
the Build, the selected SDK and a fixed Linux x86-64 provider policy.
The unit of this result is **one service program**. These four
programs exercise parts of the [hosted CLI](PSISYNC-HOSTED-CLI.md).
This audit reads files and has no authority to install a provider, issue a package lock or launch a guest.

| Direct application | Machines | Report rows | Installed table entries | Permitted host slots |
| --- | ---: | ---: | ---: | --- |
| `indexed_arguments` | 90 | 1,791 | 9 | 6 openat, 7 close, 9 read |
| `errors` | 75 | 1,152 | 3 | 5 write |
| `metadata_query` | 538 | 5,452 | 74 | 125 newfstatat |
| `round_trip` | 130 | 1,652 | 15 | 15 mmap, 16 munmap |

Each row counts an independent Linux x86-64 Rust publication and a
byte-identical retained direct launch. Together the four snapshots have
833 machines, 10,047 synchronization report rows and 101 binding entries.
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
competing bindings or providers. There is no new serial effect class.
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

Use the [reviewed Omega revision](https://github.com/CathedralOS/Omega/tree/b017245f305d538bd666522140229981902c9b1a)
from [Omega #18597](https://github.com/CathedralOS/Omega/pull/18597) and
an absolute path to the compiler built from it. The inspector and program
must use the same wire revision. Keep the original project paths for
verification. Copying the files to a new project changes the owner.

Run the following in Bash from the proof repository. No saved-program
authority is needed.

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

All four saved images refused before dispatch on the reviewed compiler
without independently supplied receiver authority. Each reported a
missing provider and exited with status 200. The original argument probe
lacked three host methods and the diagnostic probe lacked one.
An earlier attempt to prepare a fresh receiver lock for the argument Build with
`omega packages update --project . --target linux_x86_64 --offline --build-input build.omg --build-input main.omg`
stopped at machine 0, tag 152. Full `system` package review encountered
callback applications. This is a global publication obligation.
Neither granting a provider based on the producer's image nor suppressing
that check is permitted. Keep these launches unverified until the
receiver independently approves a valid package and the direct and saved
installations can be compared.
