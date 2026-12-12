# Direct Lean source check for raw Psi guards

[PsiGuardSource.lean](PsiGuardSource.lean) reads the self-host guard fragment
as data. [PsiGuardCheck.lean](PsiGuardCheck.lean) loads five files from one
Omega checkout and runs the checker. This path uses neither generated Lean
nor a Python recognizer.

## Run

From `soundness/synchronization`, set `OMEGA_ROOT` to the checkout to inspect.
The following commands build in a fresh directory and run the controls.

```sh
set -eu
export LEAN_PATH="$(mktemp -d)"
for module in Wire PsiRawGuard PsiGuardSource
do
  lean -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean"
done
lean -DwarningAsError=true --run PsiGuardCheck.lean --test "$OMEGA_ROOT"
```

Omit `--test` to check just the supplied checkout. A missing file, unsupported
guard or failed control produces a nonzero exit. The tests change in-memory
copies. They cover stale slots, changed bounds, missing or weakened guards,
duplicates, a new public route and malformed syntax. An extra occurrence of
the module validity check exercises an equivalent source variant.

## Checked fragment

The paths below are relative to `source/subsystems/interpreter`.

| Input | What the checker reads |
| --- | --- |
| `psi_wire_codec.omg` | Live table field types and capacities, synchronization constants, range test and the validity switch. The declared `P_OP_` values and switch arms must agree. |
| `psi_wire_sync.omg` | Vocabulary constants and the complete one-based descending scan. |
| `psi_wire_progress.omg` | Span arithmetic, machine and block traversals, the ordinary execution conjunction and the observation guard. |
| `instructions/execution/startup.omg` | Entry variants and the outer start transition up to frame construction. |
| `instructions/execution/execution.omg` | Four resume modes, guarded loop entry, iteration, frame slot and PC checks, and dispatch up to the selected operation or terminator. |

The lexer accepts the punctuation used here, line comments and LF or CRLF.
It distinguishes multi-character operators from separated punctuation.
Declaration splitting checks delimiter balance and name uniqueness. The
recognizer checks explicit guard syntax, relevant imports and the inventory
of direct public `PsiModule` signatures in these files. Most guard constructs
have one supported token form. The validity switch, numeric bounds and
ordinary conjunction are parsed into data. The conjunction accepts up to
eight terms from a closed set and requires all four obligations.

## Theorems and assumptions

`check_exact` identifies the parsed program and the required bounds and
clauses. `mark_matches` and `ordinary_matches` connect its evaluation to
[PsiRawGuard](PsiRawGuard.lean), using the validity function obtained from
the supplied source. `start_guarded` requires ordinary admission even when
other entry conditions and frame construction succeed. `dispatch_plain`
quantifies over arbitrary resumed slots and PCs. Each fetched operation
is live, is in the parsed tag table and is outside 188 through 191.
`raw_denied` refuses both startup and resume if **any** live slot carries
one of those four tags. This covers the in-memory table after wire decoding.
Tag 192 is the internal square-root operation.

The connection ends at the semantics of this restricted grammar. The
fixed syntax productions and their interpretation still need review against
the Omega language. This checker assumes well-typed source with ordinary
name resolution and an immutable module during dispatch. It does not prove
the general lexer, compiler, code generation, loader remapping, arithmetic
execution of unrelated operations or the effects of opaque helpers. It treats
entry matching and observation analysis as arbitrary Boolean results.
The file reader, Lean toolchain and execution of the checker remain trusted.

The wider [Python audit](psi_guard.py) still covers other files, including
the host and provider wrappers, decoder, leaf evaluator, and package-wide
public API inventory. This direct check supplies an independent obligation
for the five named files. It confers no executable admission authority.
