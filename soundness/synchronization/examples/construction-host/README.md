# Checking Construction with a Linux console provider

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

Use [Omega 94c1481e](https://github.com/CathedralOS/Omega/commit/94c1481e6fb41a445709d332eb36baae69cc5a66).
Set OMEGA and OMEGA_BIN to absolute paths to that checkout and its
compiler. Run the following in Bash at the root of omega-proofs.

```bash
set -eu
example="$PWD/soundness/synchronization/examples/construction-host"
stage=$(mktemp -d)
sdk="$OMEGA/source/library"
export OMEGA_LIBRARY_ROOT="$stage/library"
unset OMEGA_HOST_PACKAGE_LOCK OMEGA_HOST_PACKAGE_LOCK_BLAKE3
mkdir -p "$stage/project" "$stage/library/system"
cp -a "$sdk"/{core,build,arch,allocation,allocation_bump,packages.tsv} "$stage/library/"
cp "$OMEGA"/source/application/construction/*.omg "$stage/project/"
(cd "$stage/project" && sha256sum --check "$example/application.sha256")
while read -r hash file; do
    if [[ "$file" == build.omg ]]; then
        cp "$example/build.omg" "$stage/library/system/"
    else
        mkdir -p "$stage/library/system/$(dirname "$file")"
        cp "$sdk/system/$file" "$stage/library/system/$file"
    fi
done <"$example/inventory.sha256"
(cd "$stage/library/system" && sha256sum --check "$example/inventory.sha256")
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
    source/application/construction/main.omg
```

The work budget measures admission. Lean checks every instruction
position and the installed provider graph independently of execution
traces. Faithful Rust extraction, host service behavior and deployment
remain trusted. A test lock does not authorize a deployment.
