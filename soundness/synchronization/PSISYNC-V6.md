# PSISYNC v6 compiler closure

[Ordinary compiler compatibility](PSISYNC-V6.1.md) tracks the reporting phase.

The [compiler theorem](PsiCompilerSafety.lean) applies to the executable
produced by the v6 source compiler. It accepts an Omega source file and a
deployment generation. No hand-written synchronization reference, rank
vector or execution trace is required. An optional untrusted worker image
can come from either existing PSISYNC v1 producer.

This first source contract covers **one local atomic Boolean cell in a
closed unit entry**. The ordinary Rust and self-host compiler commands do
not invoke this compiler. An ordinary build, a saved Psi artifact or a
successful progress check alone carries no v6 guarantee.

## Reproduce

From omega-proofs, set OMEGA to the matching checkout of
[Omega #14625](https://github.com/CathedralOS/Omega/pull/14625). Use
the repository Lean release.

```sh
set -eu
work=$(mktemp -d)
printf '%s' 20261212-release > "$work/current"
src="$OMEGA/samples/spec/language/atomic_boolean_store/main.omg"
python3 -B verify_soundness.py --psi-build-compiler "$OMEGA" "$work/omega-certified"
"$work/omega-certified" compile "$work/current" "$src" "$work/app"
"$work/omega-certified" run "$work/current" "$src" "$work/app"
python3 -B verify_soundness.py --synchronization "$OMEGA"
```

Append a proposal path to the compile command for translation validation.
The output path must be new. Run always requires an existing complete
file and independently supplied source and generation. Changing even a
comment requires recompilation. The deployment must protect those inputs
and retire superseded generations. This format has no signature service.

## Source and compilation boundary

[The example](examples/local_boolean.omg) shows the entire accepted file
shape, including imports, type, entry and both continuations. The body may
contain 1–62 statements between the declaration of cell and the final
read. Each statement is one of the following forms.

```text
cell.value.store(true, Publish);
publish(@cell, true);
|atomic|::fence(|fence_ordering|::FenceOrdering::Receive);
```

At least one store is mandatory. The shared-borrow helper must be present
exactly when called and have the checked body. All writes are true, all
reads use Receive, and the single cell cannot escape. The load branches
to the unit continuation or a trap. Unknown operations, different memory
orders, extra declarations, other call targets and additional control
flow fail extraction. The source limit is 16,384 bytes. Only line comments
and whitespace are insignificant for parsing.

1. [Extraction](PsiCompilerSource.lean) checks UTF-8, tokenizes the whole
   file and requires exact token reconstruction. Success proves agreement
   with the rendering of the extracted body and existence of a write.
   It does not search a larger module for familiar operations.
2. [Lowering](PsiCompilerLower.lean) represents both direct and helper
   stores as publications on signal 1. A private fence can take zero Psi
   steps because the only observer is this worker. The source invariant
   proves the load can only see true. This justifies its translation to
   an enabled wait. Forward and backward simulation relate source effects
   to executed steps. The runtime proof uses the immutable one-worker
   program, including the terminal return.
3. [Compilation](PsiCompilerGate.lean) compares all proposal bytes to
   the reconstructed image and invokes v3 issuance before returning an
   executable. The file starts with OMGSYNC and byte 6. An outer v3 frame
   binds the exact source and epoch to the inner certificate, including
   reference and image. Both frames use fifteen zero ranks. The loader
   checks the entire encoding and reruns v3 admission. The injectivity
   proof excludes substitution even when two sources lower identically.
4. [Safety](PsiCompilerSafety.lean) defines successful compilation by the
   executable compiler returning the file. It proves admission from that
   success and proves a reachable state exists exactly for a successful
   compilation with the deployment inputs. Every reachable state refines
   a safe source state. An actual successful run implies source return.
   The theorem excludes internal deadlocks. It makes no unconditional
   promise about scheduling, OS progress or external I/O.
5. [Target guards](PsiCompilerTargets.lean) prove the one-based scan
   excludes every explicit worker tag in the live table. The strengthened
   scan also excludes unknown opcodes. The [raw interpreter check](PSISYNC-V6.2.md)
   covers saved operation selectors and block terminators.
   [The source audit](PsiCompilerTargetsCheck.lean) checks the complete
   declarations in both imported standard library files, the scan,
   outer target checks and refusal arms in six places in Omega.
   These are common admission, hosted target dispatch, both ready-plan
   emitters, AArch64 planning and direct Wasm lowering. The separate saved Psi
   proposal route remains available. The file header also excludes
   ordinary Rust and self-host Psi headers.

## Tracking convergence

The synchronization suite with an Omega checkout checks the
[coverage register](PSISYNC-V6.json) and reruns v6 on sample and application
entry files. A change in the set of admitted paths requires review. The
standalone compiler suite is available with
`python3 -B verify_soundness.py --psi-compiler "$OMEGA"`.

| Dimension | Baseline | Interpretation |
| --- | --- | --- |
| Source coverage | 0/21 full, 3/21 restricted (14.29%) | Restricted store, fence and load. The denominator is the reviewed Psi tag inventory for atomics, tasks, activations, IRQs and explicit workers. It is a proxy for language coverage. |
| Outside mandatory v6 admission | 5/6 reviewed execution families | Rust interpreter and native, self-host Psi, native and Wasm. The six guarded target entry sites exclude tags 170–176, while general atomics and other obligations remain. |
| Trust register | 8 component groups | Reviewed dependencies listed in the register. The [review manifest](PSISYNC-V6.sha256) pins lexical recognition, source auditing and host I/O. |
| Omega applications | 0/4 (0%) | Every main.omg under source/application outside tests directories. This counts repository applications only. |
| Program samples | 0/387 (0%) | All samples/programs main files including programs with no synchronization. This is a repository proxy. There is no production workload census. |
| Specification samples | 2/1,577 (0.13%) | Two paths with identical Boolean-cell source. The denominator includes negative fixtures. |

To measure a deployment corpus locally, put one absolute entry file path
per line in a manifest. Run `"$work/omega-certified" measure "$work/current" manifest`
with the compiler and generation from the example above. On success each
output line names an entry that compiled and completed a certified run.
Divide the number of output lines by the number of nonempty input lines.
An I/O error invalidates the measurement.

The tag and route inventories are deliberately scoped. The suite checks
for changes to names in the enumerated tag families, constants, guards
and sample acceptance. Route and trust inventories require manual review
when new backends, entry paths or dependencies appear. No whole-language
completeness theorem follows from these counts.

## Remaining work

The source semantics assume agreement with the Omega lexer, bindings,
standard library imports and atomic semantics. The guard audit assumes
that matched source patterns implement the modeled checks and that
unexamined continuations behave as specified. Lean execution, compilation,
linking and the deployment environment remain trusted. No project axioms
are used. The previous PSISYNC proofs over explicit worker descriptions
remain separate from source-level coverage.

Closing the general compiler contract requires complete extraction before
optimization, preservation evidence through both ordinary compiler pipelines,
mandatory checks at every product entry and refinement for additional
runtime operations. General branches, recursion, dynamic workers, resource
aliasing, arbitrary external providers and ARM weak-memory refinement are
still open.
