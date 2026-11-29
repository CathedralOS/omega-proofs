"""Verify the Lean declarations and their Omega ports from the two pinned revisions."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass


ROOT = Path(__file__).resolve().parent
COMPILER = ROOT / ".omega"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


@dataclass(frozen=True)
class NegativeControl:
    original: str
    replacement: str
    refusal: tuple[str, ...]


@dataclass(frozen=True)
class Port:
    name: str
    lean_file: str
    lean_theorem: str
    controls: list[NegativeControl]
    source_name: str = "law.omg"
    axiom_dependencies: tuple[str, ...] = ()
    replay: bool = True
    source_directory: str = ""


PORTS = (
    Port(
        "Eq.symm", "EqSymm", "eqSymm",
        [
            NegativeControl("requires |proof|::Identity::<T>($x, $y)", "", (
                "cannot prove ensures contract for exit from eq_symm",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("ensures |proof|::Identity::<T>($y, $x)", "ensures !|proof|::Identity::<T>($y, $x)", (
                "!|proof|::Identity::<T>($y, $x).", "the goal is false",
            )),
        ],
        source_name="generic.omg",
        replay=False,
    ),
    Port(
        "Eq.symm.Bool", "EqSymm", "eqSymmBool",
        [
            NegativeControl("ensures y == x", "ensures y != x", (
                "cannot prove ensures contract for exit from eq_symm", "y != x",
            )),
            NegativeControl("requires x == y", "", (
                "cannot prove ensures contract for exit from eq_symm", "y == x",
            )),
        ],
    ),
    Port(
        "List.append_nil", "ListAppendNil", "listAppendNilType",
        [
            NegativeControl("append::<T>(xs, List::Nil), xs", "append::<T>(xs, xs), xs", (
                "cannot prove ensures contract for `append_nil` in the case", "::Cons`", "no available equality",
            )),
            NegativeControl("append_nil::<T>(tail);", "", (
                "cannot prove ensures contract for `append_nil` in the case", "::Cons`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.append_assoc", "ListAppendAssoc", "listAppendAssocType",
        [
            NegativeControl(
                "append::<T>(xs, append::<T>(ys, zs))", "append::<T>(xs, append::<T>(zs, ys))",
                ("cannot prove ensures contract for `append_assoc` in the case", "::Nil`"),
            ),
            NegativeControl("append_assoc::<T>(tail, ys, zs);", "", (
                "cannot prove ensures contract for `append_assoc` in the case", "::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.length_append", "ListLengthAppend", "listLengthAppendType",
        [
            NegativeControl(
                "add(length::<T>(xs), length::<T>(ys)))",
                "Nat::Succ { prev: add(length::<T>(xs), length::<T>(ys)) })",
                ("cannot prove ensures contract for `length_append` in the case", "::Nil`"),
            ),
            NegativeControl("zero_add(length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Nil`",
            )),
            NegativeControl("length_append::<T>(tail, ys);", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Cons`",
            )),
            NegativeControl("succ_add(length::<T>(tail), length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.length_append.Bool", "ListLengthAppend", "listLengthAppendBool",
        [
            NegativeControl(
                "add(length(xs), length(ys)))", "Nat::Succ { prev: add(length(xs), length(ys)) })",
                ("cannot prove ensures contract for `length_append` in the case `List::Nil`",),
            ),
            NegativeControl("zero_add(length(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Nil`",
            )),
            NegativeControl("length_append(tail, ys);", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Cons`",
            )),
            NegativeControl("succ_add(length(tail), length(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "Nat.mul_add", "NatMultiplication", "natMulAdd",
        [
            NegativeControl("add(mul(a, b), mul(a, c))", "add(mul(a, b), c)", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_add(a, b, prev);", "", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
            )),
            NegativeControl("add_assoc(mul(a, b), mul(a, prev), a);", "", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.mul_assoc", "NatMultiplication", "natMulAssoc",
        [
            NegativeControl("mul(a, mul(b, c))", "mul(a, b)", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Zero`",
            )),
            NegativeControl("mul_assoc(a, b, prev);", "", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_add(a, mul(b, prev), b);", "", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "UInt64.le_trans", "UInt64LeTrans", "uint64LeTrans",
        [
            NegativeControl("ensures x <= z", "ensures x < z", (
                "cannot prove ensures contract for exit from le_trans", "x < z.",
            )),
            NegativeControl("ensures x <= z", "ensures z <= x", (
                "cannot prove ensures contract for exit from le_trans", "z <= x.",
            )),
            NegativeControl("requires x <= y", "", (
                "cannot prove ensures contract for exit from le_trans", "x <= z.",
            )),
            NegativeControl("requires y <= z", "", (
                "cannot prove ensures contract for exit from le_trans", "x <= z.",
            )),
        ],
        axiom_dependencies=("propext",),
    ),
    Port(
        "Nat.add_comm", "NatAddComm", "natAddComm",
        [
            NegativeControl("add(a, b), add(b, a)", "add(a, b), b", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Zero`",
            )),
            NegativeControl("add_comm(a, prev);", "", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
            )),
            NegativeControl("succ_add(prev, a);", "", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
            )),
        ],
        replay=False,
    ),
    Port(
        "Bool.and_comm", "BoolAndComm", "boolAndComm",
        [
            NegativeControl("(y && x)", "(y || x)", (
                "cannot prove ensures contract for exit from and_comm", "x && y == y || x",
            )),
        ],
    ),
    Port(
        "Bool.and_assoc", "BoolAndAssoc", "boolAndAssoc",
        [
            NegativeControl("(y && z)", "(y || z)", (
                "cannot prove ensures contract for exit from and_assoc", "x && y && z == x && y || z",
            )),
        ],
    ),
    Port(
        "Eq.trans", "EqTrans", "eqTrans",
        [
            NegativeControl("requires |proof|::Identity::<T>($y, $z)", "", (
                "cannot prove ensures contract for exit from eq_trans",
                "no available equality proves the stated Identity",
            )),
        ],
        source_name="generic.omg",
        replay=False,
    ),
    Port(
        "Eq.trans.Bool", "EqTrans", "eqTransBool",
        [
            NegativeControl("ensures x == z", "ensures x != z", (
                "cannot prove ensures contract for exit from eq_trans", "x != z",
            )),
            NegativeControl("requires y == z", "", (
                "cannot prove ensures contract for exit from eq_trans", "x == z",
            )),
        ],
    ),
    Port(
        "List.length_reverse", "ListLengthReverse", "listLengthReverseType",
        [
            NegativeControl(
                "length::<T>(reverse::<T>(xs)), length::<T>(xs)",
                "length::<T>(reverse::<T>(xs)), Nat::Succ { prev: length::<T>(xs) }",
                ("cannot prove ensures contract for `length_reverse`", "no available equality"),
            ),
            NegativeControl("length_reverse_aux::<T>(xs, List::Nil);", "", (
                "cannot prove ensures contract for `length_reverse`", "no available equality",
            )),
            NegativeControl("length_reverse_aux::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Cons`",
            )),
            NegativeControl("zero_add(length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Nil`",
            )),
            NegativeControl("succ_add(length::<T>(tail), length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_append", "ListReverseAppend", "listReverseAppendType",
        [
            NegativeControl(
                "append::<T>(reverse::<T>(ys), reverse::<T>(xs))",
                "append::<T>(reverse::<T>(xs), reverse::<T>(ys))",
                ("cannot prove ensures contract for `reverse_append`", "no available equality"),
            ),
            NegativeControl("aux_inputs::<T>(tail, ys, List::Cons { head: head, tail: acc });", "", (
                "cannot prove ensures contract for `aux_inputs` in the case", "::Cons`",
            )),
            NegativeControl("aux_suffix::<T>(tail, List::Cons { head: head, tail: acc }, suffix);", "", (
                "cannot prove ensures contract for `aux_suffix` in the case", "::Cons`",
            )),
            NegativeControl("aux_inputs::<T>(xs, ys, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_append`", "no available equality",
            )),
            NegativeControl("aux_suffix::<T>(ys, List::Nil, reverse::<T>(xs));", "", (
                "cannot prove ensures contract for `reverse_append`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse", "ListReverseReverse", "listReverseReverseType",
        [
            NegativeControl("reverse::<T>(reverse::<T>(xs)), xs", "reverse::<T>(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse`", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice`", "::Cons", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(xs, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_reverse`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse.instances", "ListReverseReverse", "listReverseReverseInstances",
        [
            NegativeControl("reverse::<T>(reverse::<T>(xs)), xs", "reverse::<T>(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice", "::Cons", "no available equality",
            )),
            NegativeControl("reverse::<bool>(reverse::<bool>(xs)), xs", "reverse::<bool>(xs), xs", (
                "cannot prove ensures contract for `demand_bool`", "no available equality",
            )),
            NegativeControl("reverse::<u64>(reverse::<u64>(xs)), xs", "reverse::<u64>(xs), xs", (
                "cannot prove ensures contract for `demand_u64`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse.UInt64", "ListReverseReverse", "listReverseReverseUInt64",
        [
            NegativeControl("reverse(reverse(xs)), xs", "reverse(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse`",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("aux_twice(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice` in the case", "::Cons",
                "no available equality proves the stated Identity",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
)


def run(args, *, cwd=ROOT, env=None, expected=(0,)):
    result = subprocess.run(
        args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        encoding="utf-8", errors="replace",
    )
    if result.returncode not in expected:
        raise RuntimeError(
            f"{subprocess.list2cmdline([str(x) for x in args])} exited "
            f"{result.returncode} (expected {expected})\n{result.stdout}"
        )
    return result.stdout


def lean_toolchain():
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        raise RuntimeError("Install elan or set LEAN to the pinned lean executable.")
    version = run([lean, "--version"])
    if LEAN_COMMIT not in version:
        raise RuntimeError(f"Expected Lean commit {LEAN_COMMIT}. Got {version.strip()}")
    print(version.strip(), flush=True)
    return lean, version.strip()


def prepare_compiler():
    revision = (ROOT / "omega-revision").read_text().strip()
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise RuntimeError("omega-revision must contain a full commit hash.")
    if not COMPILER.exists():
        run(["git", "init", COMPILER])
        run(["git", "remote", "add", "origin", "https://github.com/CathedralOS/Omega.git"], cwd=COMPILER)
    current = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=COMPILER,
                             capture_output=True, text=True)
    if current.stdout.strip() != revision:
        if run(["git", "status", "--porcelain"], cwd=COMPILER).strip():
            raise RuntimeError("The local .omega checkout has changes. Preserve them before updating the pin.")
        run(["git", "fetch", "--depth=1", "origin", revision], cwd=COMPILER)
        run(["git", "checkout", "--detach", revision], cwd=COMPILER)
    if run(["git", "status", "--porcelain"], cwd=COMPILER).strip():
        raise RuntimeError("The pinned Omega checkout must be clean for a reproducible build.")
    print(f"Building Omega {revision}", flush=True)
    build = run(["mbx", "build", "-p", "omega", "--message-format=json"], cwd=COMPILER)
    for line in build.splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if item.get("reason") == "compiler-artifact" and item["target"]["name"] == "omega" and item.get("executable"):
                return Path(item["executable"])
    raise RuntimeError(f"The build did not report an omega executable.\n{build[-3000:]}")


def verify_port(port, lean, version, omega, out):
    source = ROOT / "proofs" / (port.source_directory or port.name) / port.source_name
    lean_report = run([lean, ROOT / "lean" / f"{port.lean_file}.lean"])
    (out / "lean.log").write_text(f"{version}\n{lean_report}", encoding="utf-8")
    dependencies = ("depends on axioms: [" + ", ".join(port.axiom_dependencies) + "]"
                    if port.axiom_dependencies else "does not depend on any axioms")
    if f"'OmegaProofs.{port.lean_theorem}' {dependencies}" not in lean_report.splitlines():
        raise RuntimeError(f"Unexpected Lean axiom report for {port.name}:\n{lean_report}")
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(COMPILER / "source" / "library"))

    def compiler(*args, expected=(0,)):
        return run(["mbx", "exec", str(omega), *args], cwd=source.parent, env=env, expected=expected)

    report = compiler("--check", source.name)
    (out / "omega-check.log").write_text(report, encoding="utf-8")
    text = source.read_text(encoding="utf-8")
    for index, control in enumerate(port.controls, 1):
        if text.count(control.original) != 1:
            raise RuntimeError(f"Expected one occurrence of {control.original!r} in {source}.")
        negative = out / f"negative-{index}"
        negative.mkdir()
        twin = negative / source.name
        twin.write_text(text.replace(control.original, control.replacement), encoding="utf-8")
        refusal = compiler("--check", str(twin), expected=(1, 2))
        (negative / "omega-refusal.log").write_text(refusal, encoding="utf-8")
        if not all(fragment in refusal for fragment in control.refusal):
            raise RuntimeError(f"Unexpected negative-control diagnostic for {twin}.\n{refusal}")
    if not port.replay:
        print(f"{port.name} passed Lean and Omega source checks and its negative controls. "
              f"Evidence: {out}", flush=True)
        return
    artifact = out / "theorem.psi"
    compiler("--emit-psi", str(artifact), "main.omg")
    replay = run(["mbx", "run", "--locked", "--manifest-path", ROOT / "receiver" / "Cargo.toml",
                  "--", port.name, artifact], cwd=COMPILER, env=env)
    (out / "omega-replay.log").write_text(replay, encoding="utf-8")
    print(f"{port.name} passed Lean verification, Omega compilation, saved-proof replay, "
          f"and its negative controls. Evidence: {out}", flush=True)


def verify():
    lean, version = lean_toolchain()
    omega = prepare_compiler()
    output_base = ROOT / ".out"
    output_base.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="verification-", dir=output_base))
    for port in PORTS:
        directory = out / port.name
        directory.mkdir()
        verify_port(port, lean, version, omega, directory)

    # These artifacts have the same three Boolean inputs. The supplied proof
    # must still match the theorem the receiver was asked to verify.
    mismatch = run(
        ["mbx", "run", "--locked", "--manifest-path", ROOT / "receiver" / "Cargo.toml",
         "--", "Eq.trans.Bool", out / "Bool.and_assoc" / "theorem.psi"],
        cwd=COMPILER, expected=(1,),
    )
    (out / "cross-theorem-refusal.log").write_text(mismatch, encoding="utf-8")
    if "unexpected theorem contract" not in mismatch:
        raise RuntimeError(f"Expected the receiver to reject the unrelated certificate.\n{mismatch}")
    print("Receiver refused the associativity artifact supplied for equality transitivity.", flush=True)


if __name__ == "__main__":
    try:
        verify()
    except (OSError, RuntimeError) as error:
        sys.exit(str(error))
