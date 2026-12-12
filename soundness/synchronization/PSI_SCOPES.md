# Structured PSISYNC scopes and bounded repetition

The `scoped` profile extends the [v2 reference language](PSISYNC-V2.md)
with two prefix forms. Each takes a body and a continuation. Both are
complete trees, each ending in its own `return`. The bounds and rank
rules of the frozen executable stay in force. This syntax is for PSISYNC
worker descriptions. It makes no claim about parsing arbitrary Omega source.

| Form | Execution |
| --- | --- |
| `scope:x BODY NEXT` | Acquire lock x, enter BODY with the caller's holds suspended, release x on return and continue at NEXT. |
| `repeat:n BODY NEXT` | Run BODY in a fresh activation n times and continue at NEXT. |

The integer is canonical decimal from 1 through 15. Every scope must
descend in lock rank from all current holdings. Its body starts with
no local holds. It cannot release or reacquire a suspended caller lock.
Each body must return free of local holds. Notifications remain latched.
The rank checker conservatively requires waits to be valid even without
relying on a previous iteration or child to publish.

The example [scoped.scoped](examples/scoped.scoped) acquires lock 1 and
runs two inner scopes on lock 2. A second worker tries lock 1 and publishes
a different signal on each branch. Steps may interleave at every generated
operation. A scoped lock does not make an entire block indivisible.

## Translation and admission

[PsiScopes.lean](PsiScopes.lean) parses at most 16,384 source bytes, 16
workers and 64 source tokens per worker. It checks the expanded budget
**before** materializing any copies. `cost_exact` proves equality to the
actual number of v2 nodes. The scope contributes three nodes in addition
to its two trees. The loop contributes one callback and the body per
iteration, then its continuation once. Each expanded worker must fit 64
nodes including every terminal return. A scope uses callback label x
and a repetition uses label 1. The body and continuation are embedded
in the tree, so the label never resolves an external function.

`lower_exact` checks the expanded text by parsing it with the frozen v2
reader. `admission` ties successful v3 admission to the expanded worker
trees and every image byte. The deployment pins the original input to
the scoped entry. V3 certificates bind the canonical expanded reference,
generation, image and ranks. Two sources with identical expansions can
use the same evidence in the same generation. Rotate the generation
if a source-only change must invalidate earlier evidence.

[PsiScopesSafety.lean](PsiScopesSafety.lean) defines a source checker that
checks a repeated body once. `verify_exact` and `check_exact` prove
equivalence to checking every expanded copy in v2. `source_checked`
recovers this judgment and the actual certificate ranks after admission.
`scope_entry` proves refusal on a busy lock and exact ownership after
acquisition and body entry. `scope_exit` proves that a clean body restores
the original holdings and continuation while preserving all publications.
`repeat_entry` and `repeat_return` describe one iteration and the
remaining continuation.

## Example

From `soundness/synchronization`, set `LEAN_PATH` to a build of the
v3 kernel and the two scope proof modules. The CLI creates new files
only. Translation checks syntax, budget and exact expansion. The separate
v3 issuer checks the safety obligations, and execution checks admission
again.

```sh
set -eu
work=$(mktemp -d)
printf '%s' 20261212-release > "$work/current"
lean -DwarningAsError=true --run PsiScopesRun.lean examples/scoped.scoped \
    "$work/expanded.sync" "$work/worker.psisync"
lean -DwarningAsError=true --run PsiProductionKernel.lean issue v2 \
    "$work/current" "$work/expanded.sync" "$work/worker.psisync" \
    examples/scoped.ranks "$work/evidence"
lean -DwarningAsError=true --run PsiProductionKernel.lean deliver v2 \
    "$work/current" "$work/expanded.sync" "$work/worker.psisync" "$work/evidence"
lean -DwarningAsError=true --run PsiScopesTest.lean
```
