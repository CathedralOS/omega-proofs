# Interpreter inventory and restricted callers

[PsiGuardInventory.lean](PsiGuardInventory.lean) checks the public
`PsiModule` interface and the callers of two package-private operations.
[PsiGuardInventoryCheck.lean](PsiGuardInventoryCheck.lean) reads the
checkout directly. It does not invoke Python or splice source into Lean.

## Running the check

Run from `soundness/synchronization` with `OMEGA_ROOT` set to the checkout.
Omit `--test` to check the supplied sources without the in-memory controls.

```sh
set -eu
export LEAN_PATH="$(mktemp -d)"
for module in Wire PsiRawGuard PsiGuardSource PsiGuardInventory
do
  lean -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean"
done
lean -DwarningAsError=true --run PsiGuardInventoryCheck.lean --test "$OMEGA_ROOT"
```

The runner descends through `source/subsystems/interpreter`, reads every
`.omg` file, and passes relative paths and contents to the checker. It
refuses links, unusual file types, unreadable paths and directory depth of
64 or more below that root. The file count is informational. An unrelated
new file can pass. A newly exposed module entry requires explicit review
of its location and role.

## Acceptance

The checker compares multisets, so file enumeration order is immaterial.
It records the exact path and name of each top-level public machine whose
signature contains the `PsiModule` token, including generic machines and
result types. The current catalog has 27 dispatch entries and 36 inspection,
construction, storage or test entries. Moving a declaration, adding one
or declaring an entry twice changes the inventory.

The two package-private definitions have nine approved call occurrences.

| Target | Enclosing top-level machine | Count |
| --- | --- | ---: |
| `eval_simple_inner` | `eval_simple_op` | 1 |
| `eval_simple_inner` | `resume_until` | 1 |
| `run_host_steps` | `psi_run_module_with_host` | 1 |
| `run_host_steps` | `psi_resume_native_provider_with_host` | 1 |
| `run_host_steps` | `psi_resume_after_output` | 1 |
| `run_host_steps` | `psi_resume_after_byte` | 1 |
| `run_host_steps` | `psi_resume_after_line` | 1 |
| `run_host_steps` | `run_host_steps` | 2 |

Every use of either identifier must match an approved token pattern, even
if an occurrence is passed as a value or placed inside a local helper.
The patterns include the argument lists and the expected qualification.
The checker also verifies required imports and alias bindings. Its lexer
separates comments and quoted strings from code and rejects malformed
delimiters and unsupported declarations in the inspected fragment. Files
without any of the three identifier substrings cannot contribute an entry
in this grammar and skip tokenization.

The controls exercise added APIs, generic and result-only signatures,
new private references, duplicate definitions, missing declarations,
recursion count changes, incorrect qualifiers, changed imports and arguments,
malformed source, and inert comments and strings.

## What the proofs establish

* `accept_exact` equates acceptance with successful projection and the
  three multiset checks.
* `file_covered` shows that every supplied file produced a report and
  every item in that report is present in the accepted inventory.
* `public_exact` and `call_counts` identify the public set and the exact
  multiplicity of every restricted edge.
* `restricted_path` and `public_root` classify every nonempty path in the
  restricted graph. A path starting at an exported entry must start at
  a classified dispatch entry. The only private source of an edge is
  the recursive host loop.

## Remaining dependencies

The proof quantifies over the supplied file list. It relies on the directory
walk, stable checkout, file decoding, Lean execution and the correspondence
between this lexical grammar and well-typed Omega source. The reviewed
catalog and import classification are explicit inputs to the specification.
The graph contains only references to the two named helpers. Its edges
record the enclosing top-level declaration, including calls within local
machines. It cannot infer reachability through other calls, type aliases,
indirect dispatch or code outside the interpreter tree.

The inventory alone establishes no control-flow dominance or runtime
deadlock theorem. Run the [direct source guard check](PSI_GUARD_SOURCE.md)
alongside it. The separate [Python audit](psi_guard.py) still checks outer
dispatch bodies, provider paths and decoder guards beyond the direct Lean
source fragment. This check removes the need to trust the Python audit for
the direct signature and private-reference inventory covered here.
