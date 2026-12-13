# Interpreter wrapper and decoder guards

`PsiGuardResidual.lean` checks the remaining dispatch wrappers and decoder
guards directly against Omega source. It runs alongside `PsiGuardSource`
and `PsiGuardInventory`. The three checks should read the same stable
checkout. No Python-generated Lean declarations or Python parser outputs
enter this checker.

## Run

From this directory, set `OMEGA_ROOT` to the Omega checkout. Run all three
source checks when reviewing interpreter changes.

```sh
set -eu
export LEAN_PATH="$(mktemp -d)"
for module in Wire PsiRawGuard PsiGuardSource PsiGuardInventory PsiGuardResidual
do
  lean -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean"
done
for module in PsiGuard PsiGuardInventory PsiGuardResidual
do
  lean -DwarningAsError=true --run "${module}Check.lean" --test "$OMEGA_ROOT"
done
```

The residual runner reads five files under `source/subsystems/interpreter`.
It rejects missing or malformed input and reports the first affected
groups. The test mode changes tokens in each of the 24 parsed wrapper
declarations, exercises 20 additional guard and constant mutations and
rejects three malformed substitutions for an opaque branch.

## Scope

| File | Checked fragment |
| --- | --- |
| `psi_wire.omg` | Ten launch, step, activation, build and argument wrappers, magic, format, vocabulary, support, error and trailing-byte checks |
| `psi_host.omg` | Ten host, stream, batch and provider wrappers, complete pending-request predicate and distinct success and refusal codes |
| `psi_wire_eval.omg` | Three index-guarded host helpers, row header emission suffix, row header and scalar parsing, opcode disambiguation, validity, capacity and generic payload checks |
| `psi_wire_exec.omg` | Public evaluator wrapper and private evaluator's layout and synchronization branch order |
| `psi_wire_codec.omg` | Format, vocabulary, buffer and opcode constants, synchronization payload predicate, little-endian marker read with truncation checks |

`coverage` proves that the multiset of those 24 dispatch names together
with the three core startup and execution names equals the dispatch
inventory. For an accepted inventory and successful residual projection
of the same files, `reviewed` gives a matching body check for every
export outside the core and the classified non-dispatch set.

The successful-path model assigns a gate to each matching wrapper.
`gate_clear` uses the progress clauses and opcode table extracted by
`PsiGuardSource`. For any modelled successful gate, every live opcode
belongs to that table and is outside the synchronization range. The
`provider` theorem also establishes that the requested index is live
and plain under the corresponding `RawGuard` predicate. The raw
single-operation wrapper additionally requires zero from the saved
classifier on the selected tag and immediate. The residual check tests
both operands. [The self-host rule](PsiSelfProjection.lean) connects
that additional test to the serial model for arbitrary selections.

`tag_exact` distinguishes a canonical destination-free synchronization
row from a malformed header and from scalar square root on wire byte
188. Internal tag 192 is rejected as wire input. This concerns the
first stage of opcode validation. `header` derives the two necessary
byte conditions used by the isolation argument from the projected magic,
format and vocabulary checks, including little-endian truncation of the
decoded vocabulary to its low byte.

## Trust boundary

The projections use the restricted lexer and declaration parser from
the other Lean checks. They rely on correct file selection, stable
source contents, Lean execution, and agreement with the Omega lexer,
typing, visibility, alias binding and evaluation rules. Literal contents
are opaque. The checker compares outer expression tokens and selected
local bodies. It permits single balanced blocks at designated guarded
arms, including provider success code and the unrelated layout-read
case. It checks only the relevant prefix or suffix of the activation,
build, batch and encoder helpers. It does not resolve arbitrary calls,
verify helper side effects, or infer machine behavior from signatures.

The assignment of checked patterns to successful-path gates, immutable
module observations during dispatch, and the interpretation of the
decoder expressions as `Header` and `sourceTag` remain reviewed modelling
assumptions. The proofs concern the projections. They do not establish
a compiler refinement theorem, full deserialization correctness,
provider liveness, or execution safety for arbitrary Omega source.
