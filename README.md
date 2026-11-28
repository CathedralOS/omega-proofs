# Omega proof ports

This repository checks Omega ports of upstream Lean theorems. The first port is
`Bool.and_comm`. For every pair of booleans, `x && y` equals `y && x`.

## Run the pilot

Install Git, Python 3.9 or newer, the pinned Lean toolchain using elan, and the
Omega project's qualified `mbx` adapter and Rust build prerequisites. From the
repository root run:

```sh
python verify.py
```

With a standalone Lean installation, set `LEAN` to its executable. The runner
checks Lean's commit, fetches the compiler revision in `omega-revision` into
`.omega/`, and builds it. Each run creates a fresh directory under `.out/`
for the saved Psi program and compiler diagnostics. Psi is Omega's portable
compiled program format.

## What the checks measure

The [Lean reference](lean/BoolAndComm.lean) checks the upstream declaration at
its exact type, repeats its `by decide` proof, and reports its transitive axiom
dependencies. The runner requires an empty axiom report for this theorem.
[Upstream source](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L98)

The [Omega theorem](proofs/Bool.and_comm/law.omg) quantifies over two built-in
booleans. Both sides use short-circuit conjunction over pure inputs. The theorem
has no hypotheses. Its empty body asks the compiler to derive its guarantee.
The [generic consumer](proofs/Bool.and_comm/main.omg) makes the compiler save
the evidence for a named theorem.

The runner changes one operator in the theorem's right-hand side and checks
that Omega reports an unproved `ensures` for that theorem. The Lean reference
checks a concrete counterexample: at `x = true` and `y = false`, the left
side is false and the changed right side is true.

The [receiver](receiver/src/main.rs) runs in a separate process. It reads the saved
Psi bytes, constructs the expected universal statement locally, and checks the
proof. Omega sorts conjunction operands, so the two sides have the same
stored form. The receiver checks that this form still contains both distinct
Boolean inputs and that the certificate uses no axioms. It then asks the
kernel to check that same proof against the changed goal and requires a type
mismatch. This is a port of the theorem statement with an Omega derivation.
Lean and Omega each check their own proof.
