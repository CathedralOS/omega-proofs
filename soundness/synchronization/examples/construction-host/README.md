# Checking Construction with a Linux console provider

Use the [pinned historical inputs](../../PSISYNC-CONSTRUCTION.md#reproduce).
The standalone application was retired in
[Omega PR 18336](https://github.com/CathedralOS/Omega/pull/18336).
This example supplies no authority for the hosted CLI.

A saved Psi program needs an installation chosen by the receiving host.
The stock `system` package includes unrelated callback declarations that
the mandatory review rejects. This example defines a separate Linux
x86-64 installation for the unchanged Construction application.
Both publisher and receiver must use the same package identity. A
package with similar service names cannot stand in for another package.

The example Build selects the ordinary console and process exit
implementations and four native console bindings. Its package contains
the sixteen complete, unmodified source files in the transitive imports
and this Build. The package manager reviews the entire new package,
including dormant bodies. The normal SDK, original application Build,
compiler configuration and checker policy are untouched.

## Stage the inputs

Use [Omega 4829b146](https://github.com/CathedralOS/Omega/commit/4829b146a754f5d2c6e4407f8e30bce0464fe842).
The bundled package identity includes the surrounding SDK inventory.
Copying all of a newer core directory changed the package key even with
identical provider files. The staging helper checks and copies the 135
support inputs and 17 system inputs into a new directory. It leaves the
installed SDK and receiving host configuration untouched.
Set OMEGA and OMEGA_BIN to absolute paths to that checkout and its
compiler. Run the following in Bash at the root of omega-proofs.

```bash
set -eu
example="$PWD/soundness/synchronization/examples/construction-host"
stage=$(mktemp -d)
sdk="$OMEGA/source/library"
app=bootstrap/omega/construction
if ! test -f "$OMEGA/$app/main.omg"; then app=source/application/construction; fi
export OMEGA_LIBRARY_ROOT="$stage/library"
unset OMEGA_HOST_PACKAGE_LOCK OMEGA_HOST_PACKAGE_LOCK_BLAKE3
mkdir "$stage/project"
python3 "$example/stage_library.py" "$sdk" "$OMEGA_LIBRARY_ROOT"
cp "$OMEGA/$app"/*.omg "$stage/project/"
(cd "$stage/project" && sha256sum --check "$example/application.sha256")
```

## Review and pin the receiving host

```bash
(
    cd "$stage/project"
    inputs=()
    for file in *.omg; do inputs+=(--build-input "$file"); done
    "$OMEGA_BIN" packages update --offline --project . --target linux_x86_64 "${inputs[@]}" ||
        [[ $? == 3 ]]
)
```

Review the staged sources and the package manager's requested decisions
in `$stage/project/build/package-manager/review-linux_x86_64.txt`.
The application requests only StandardInput, StandardOutput and
ProcessExit. The system sources include filesystem declarations.
No filesystem binding belongs in this installation. The four
LinuxX86ConsoleIo native bindings select read and write, including
their slice variants. Review the target, service requirements and
native bindings before recording decisions. The review belongs to the
staged project only.

After the host accepts those exact inputs, resume review and compute
the pin over the resulting lock bytes. The command below uses b3sum.

```bash
(cd "$stage/project" && "$OMEGA_BIN" packages update --project . --offline --resume)
export OMEGA_HOST_PACKAGE_LOCK="$stage/project/omega.lock"
digest=$(b3sum "$OMEGA_HOST_PACKAGE_LOCK")
export OMEGA_HOST_PACKAGE_LOCK_BLAKE3="${digest%% *}"
python3 verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" \
    "$app/main.omg"
```

The staged project supplies the reviewed host lock. The workload command
builds the application at `$OMEGA/$app` in either layout. Keep
its original `build.omg` with the recorded canonical project directory
when rechecking retained images. A byte-identical Build in
`$stage/project` has a different local package key when the paths differ.
Use a fresh publication to test a relocated application. The key identifies
the product and directory. The [Construction review](../../PSISYNC-CONSTRUCTION.md) checks the seven
source files independently of the package key.

Expect `service-translation profile=console boundaries=13` before the
launches and `service-build=checked profile=console direct+saved` after
both installations. Construction also requires
`construction-waits=checked direct+saved console-selector=checked`.
A missing or different provider fails the check.
On an authorized host, reuse the reviewed library and lock to compare
`samples/programs/basics/cli_mvp/main.omg` with
`samples/programs/algorithms/topological_order/main.omg` in one workload
invocation. Expect `profile=console` for the first and `profile=output` for
the second. The latter must leave the read methods unbound even though
the package offers the same console providers.

The work budget measures admission. Lean checks every instruction
position and the installed provider graph independently of execution
traces. Faithful Rust extraction, host service behavior and deployment
remain trusted. A test lock does not authorize a deployment.
