# Two Linux CLI service installations

A retained Rust Psi launch can now be checked against a second publication,
the Build, the selected SDK and a fixed Linux x86-64 provider policy.
The unit of this result is **one service program**. Neither program is
the [hosted CLI](PSISYNC-HOSTED-CLI.md). This audit reads files and has
no authority to install a provider, issue a package lock or launch a guest.

| Direct application | Machines | Report rows | Installed table entries | Permitted host slots |
| --- | ---: | ---: | ---: | --- |
| `indexed_arguments` | 90 | 1,791 | 9 | 6 openat, 7 close, 9 read |
| `errors` | 75 | 1,152 | 3 | 5 write |

The first Build offers three implementations of `read_argument`.
The selected one must be machine 3. Machines 2 and 4 must remain
unreachable, even by direct calls. The diagnostic Build offers four
methods. Only `write_line` on machine 2 and the descriptor write may
be active. The slice write is declared but must stay unbound. Missing
slots, extra grants and different candidates fail the comparison.

## What the proof covers

[CliWire.exact](PsiCliWire.lean) reads the PSIART v4 and PSITERM 325
service catalog and the control of every machine from byte zero.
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

[CliInstallation.exact](PsiCliInstallation.lean) checks the existing ten
argument inputs and six additional files. It includes the CLI diagnostic
call, the selected system library, syscall 1, the adapter binding after ABI
validation, and the distinction between a modeled stream and a reused file
descriptor. The explicit CLI workload preflight runs this review. It still
requires the full reviewed host before workload admission.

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

Use the [Omega source snapshot](https://github.com/CathedralOS/Omega/tree/691ba8e61b5c3f5093028ded40875a3793a7d21d)
and an absolute path to the compiler. The measured binary came from
[949119153b1](https://github.com/CathedralOS/Omega/tree/949119153b136d3937f8ca3b295a0e6a27bfca4d).
The reviewed adapter and SDK files agree. The inspector and the program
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
printf 'Omega diagnostic\n' | cmp - "$stage"/err/run/*/terminal.stderr
python3 -B verify_soundness.py --psi-dispatch --cli-provider "$OMEGA" linux_x86_64 \
  "$stage/args/build.omg" "$stage/args.psi" "$stage/args.inspect" "$stage"/args/run/* \
  "$stage/err/build.omg" "$stage/err.psi" "$stage/err.inspect" "$stage"/err/run/*
```

Each result must include `provider-review=checked execution=unverified`.
The [negative controls](PsiCliProviderCheck.lean) change the live provider
in the binary before the manifest check can mask a bad comparison. On
each image, thirteen provider substitutions leave the machine code and
call graph readable. Four more controls alter the Build, owner, entry
block or roster. All must fail.

## Saved launches

With no reviewed receiver lock the saved argument image lacks three host
methods and the saved diagnostic image lacks one. Both refuse before
dispatch. Preparing a fresh receiver lock for the argument Build with
`omega packages update --project . --target linux_x86_64 --offline --build-input build.omg --build-input main.omg`
stopped at machine 0, tag 152. Full `system` package review encountered
callback applications. This is a global publication obligation.
Neither granting a provider based on the producer's image nor suppressing
that check is permitted. Keep these launches unverified until the
receiver independently approves a valid package and the direct and saved
installations can be compared.
