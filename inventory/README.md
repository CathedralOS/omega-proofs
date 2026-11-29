# Inventory of Lean theorem declarations

Run this from the repository root with the same pinned Lean executable used
by `verify.py`.

```sh
python3 -B inventory/scan.py .out/lean-theorems.jsonl
```

Each JSON line describes one compiled module and lists its theorem names.
The scanner checks the Lean commit, enumerates every `.olean` under the
compiler's library root, and reads its module data with Lean. For split
modules it requires the server and private parts. Lean's final part
distinguishes theorem declarations from axioms even when a normal import
hides the proof body. Each theorem in the exported module interface appears
under `exported`. The remaining theorems appear under `private`. Module
paths and both name lists are sorted. A module with zero theorems still
gets a row.

The stock Lean 4.36.0 macOS ARM64 distribution at
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` contains **91,575 theorem
declarations in 2,591 compiled modules**, with 70,294 exported and 21,281
private. The SHA-256 of the JSONL file is
`e8d7e279bfb358553a45b69a7d81f29a74fc9cf5e8ddae9786144849dd7e2c45`.

This counts Lean's kernel declaration kind `thmInfo`, including
generated equational lemmas, macro-generated theorems and private
auxiliaries. Axioms, proofs nested inside another declaration and terms
under other declaration kinds fall outside this count. The output measures
the compiled corpus. A partial build yields a partial inventory.

For another library built with the same Lean pin, pass its compiled library
root and write a separate inventory. After `verify.py` prepares its pinned
Mathlib checkout, this command scans each locally available compiled module
under the `Mathlib` namespace.

```sh
python3 -B inventory/scan.py --library .out/upstream/mathlib4/.lake/build/lib/lean --module-prefix Mathlib .out/mathlib-theorems.jsonl
```

The verifier fetches the modules required by its registered wrappers and
their dependencies. To inventory the full namespace, put the pinned Lean
toolchain’s `bin` directory on `PATH` and fetch the published Mathlib
cache for every module. Run these commands from the proofs repository.

```sh
(cd .out/upstream/mathlib4 && lake exe cache get 'Mathlib.*')
python3 -B inventory/scan.py --library .out/upstream/mathlib4/.lake/build/lib/lean --module-prefix Mathlib .out/mathlib-theorems.jsonl
```

Compare the inventory to every tracked source module at the pinned commit.

```sh
python3 - <<'PYTHON'
import json
import subprocess
from pathlib import Path

checkout = Path(".out/upstream/mathlib4")
paths = subprocess.check_output(["git", "-C", checkout, "ls-files", "-z",
                                 "Mathlib.lean", "Mathlib/*.lean"]).decode().split("\0")
sources = sorted(path[:-5].replace("/", ".") for path in paths if path)
with open(".out/mathlib-theorems.jsonl", encoding="utf-8") as inventory:
    modules = sorted(json.loads(line)["module"] for line in inventory)
if sources != modules:
    raise SystemExit("Inventory differs from the tracked Mathlib modules")
print(f"Matched all {len(sources)} tracked Mathlib modules")
PYTHON
```

Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` contains
**459,592 theorem declarations in all 8,713 tracked Mathlib modules**, with
393,288 exported and 66,304 private. The SHA-256 of the JSONL file is
`c39407dd2cc8b1efd2179d3fbf1430edfdfa752d4329097dede488a213abb458`.
The scan covered the root `Mathlib.lean` and every tracked Lean source under
`Mathlib/`. All 26,139 compiled module parts matched their numerical Lake
content hashes.

The `Mathlib` namespace excludes other source trees in the mathlib4
repository, including its test suite, `Archive`, `Counterexamples`, and
`Wanted`. Dependencies in other library roots require separate inventories.

Use the corpus revision, module and theorem name together to identify a
declaration. For example, the elaborator generates `UInt64.le_trans` in
`Init.Data.UInt.Lemmas`. To credit a port, inspect the upstream declaration
used by its Lean wrapper, compare its quantifiers and conclusion with the
Omega source, and run the registered positive and negative checks. For
example, `List.length_append.Bool` checks a specialization of
`Init.Data.List.Basic`'s `List.length_append`. Its generic counterpart
covers the same upstream declaration with the element type left arbitrary.
The entries for `Eq.symm.Bool`, `Eq.trans.Bool`,
`List.reverse_reverse.instances` and `List.reverse_reverse.UInt64` also
refer to specializations or applications of upstream declarations.

To resolve registered ports from both the bundled distribution and Mathlib,
supply both inventories.

```sh
python3 -B inventory/registered.py .out/lean-theorems.jsonl .out/mathlib-theorems.jsonl
```

With 40 entries registered at this measurement, the report resolved 35
distinct upstream declarations and five entries explicitly marked as
specializations or applications. Rerun the command as the registry changes.

The JSON report counts registered entries, entries explicitly marked as
specializations, and distinct referenced upstream declarations. The visibility
breakdown counts each exact declaration once as exported or private.
For example, `Mathlib.Data.Nat.Dist` contains 22 exported theorem declarations
and 16 private arithmetic proofs generated after unfolding `Nat.dist`.
Their names differ even when they prove definitionally equal propositions.
The private wrappers check the exact kernel constant they cite.
The report maps the
known specialized wrapper names to their upstream theorem, then requires one
exact declaration-name match in the supplied inventories. An absent or
ambiguous match fails the command. Lean can emit the same generated equation
in several compiled modules. A port can specify the exact `inventory_module`
where its wrapper takes the equation. For example, the two `Nat.factorial`
equations are counted once each using the SuperFactorial module that emits
them. A missing or duplicate match within that module still fails. Additional inventory paths can be passed
when the registry includes external libraries. Rerun `verify.py` for test
evidence. Review each statement’s universe, element type and assumptions before
claiming equivalence.
