"""Reconcile the hosted CLI review with the fixed Construction input set."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from . import psi_cli_packages


SOURCE = Path(__file__).resolve().parent
BASELINE = "c97159e04b8a59eacd2cc3192d7611e5082d327d31904b244108d367ab0cf575"
INVENTORY = "30c17ccb25f8b1e6e7b1cb10ce2cf0ea4f19fb2e8640f5cf7d6f61f766a5f97a"
RECEIVER = "29795f0a520edc4755aaaeb1ccbf76b142ffc031104de0cf02a005afdaf15fea"
LAUNCH = "3c3ccb143f7ac9989b919c9966ae2c18780a1b81b8b45bcfb318c85c77c0370e"
REVIEWS = {"imports", "retired", "provision", "serial", "storage", "receiver", "publication",
           "package", "fixture", "inspection", "restriction", "places", "codec", "codegen"}
OPEN = {"pending-codegen", "pending-codec"}

# Manifest ordinals and number of mandatory controls per file. References
# include the two wire definitions in the support tail (physical rows).
CODEC = {183: 24, 185: 11, 190: 18, 191: 3, 197: 34, 199: 6, 200: 33}
CODEGEN = {12: 2, 18: 14, 164: 6, 167: 13, 169: 8, 173: 11, 175: 4, 176: 10,
           177: 2, 180: 4, 181: 13}
REFERENCES = {11: 3, 20: 2, 39: 1, 76: 1, 79: 1, 80: 1, 82: 1, 90: 2, 187: 3,
              189: 3, 271: 6, 272: 1, 273: 10}


def pinned(name, expected):
    path = SOURCE / name
    data = path.read_bytes()
    if path.is_symlink() or sha256(data).hexdigest() != expected:
        raise RuntimeError(f"Changed hosted CLI inventory: {name}")
    return data.decode("utf-8").splitlines()


def entries(baseline, inventory):
    """One successor per historical file. Additional inputs cannot replace rows."""
    result = {}
    for i, line in enumerate(inventory, 1):
        index, group, digest, name = line.split("\t")
        if (name in result or not name.startswith(("source/", "source-rust/"))
                or ".." in Path(name).parts or str(Path(name)) != name
                or not re.fullmatch("[0-9a-f]{64}", digest)):
            raise RuntimeError(f"Invalid hosted CLI path or digest at row {i}")
        if i <= len(baseline):
            original, previous = baseline[i-1].split()
            if index != str(i):
                raise RuntimeError(f"Missing hosted CLI predecessor at row {i}")
            if original == digest:
                valid = group == ("same" if previous == name else "moved")
            else:
                valid = group in REVIEWS or group in OPEN
        else:
            valid = index == "+" and group == "support"
        if not valid:
            raise RuntimeError(f"Invalid hosted CLI review at row {i}")
        result[name] = (group, digest)
    if len(result) < len(baseline):
        raise RuntimeError("Incomplete hosted CLI inventory")
    return result


def receiver_inputs(sources):
    """Account for all predecessors. A retirement needs both absence and a checked successor."""
    rows = pinned("PSISYNC-CLI-RECEIVER.tsv", RECEIVER)
    names = list(sources)
    successors = {168: names[162], 169: names[166],
                  170: str(Path(names[162]).with_name("saved_psi_pipeline_test.omg"))}
    retired, changed, added = {}, set(), set()
    result = sources.copy()
    for line in rows:
        number, group, digest, name = line.split("\t")
        if (not name.startswith(("source/", "source-rust/")) or ".." in Path(name).parts
                or str(Path(name)) != name or not re.fullmatch("[0-9a-f]{64}", digest)):
            raise RuntimeError(f"Invalid receiver input {name}")
        if number == "+":
            if name in result or group not in ("fixture", "support"):
                raise RuntimeError(f"Invalid receiver support file {name}")
            added.add(name)
            result[name] = group, digest
            continue
        index = int(number)
        if not 1 <= index <= len(names) or index in changed or index in retired:
            raise RuntimeError(f"Invalid receiver predecessor {number}")
        old = names[index-1]
        if index in successors:
            if group != "replaced" or name != successors[index]:
                raise RuntimeError(f"Missing successor for {old}")
            retired[index] = old
            del result[old]
            if index == 170:
                if name in result:
                    raise RuntimeError("Duplicate saved Psi regression")
                result[name] = "fixture", digest
            elif result[name][1] != digest:
                raise RuntimeError(f"Unreviewed canonical successor for {old}")
        else:
            kind, previous = sources[old]
            if name != old or digest == previous or group == "replaced":
                raise RuntimeError(f"Wrong receiver update {number}")
            changed.add(index)
            result[name] = kind, digest
    if (len(sources), len(changed), retired.keys(), len(added), len(result)) != (
            282, 57, successors.keys(), 14, 294):
        raise RuntimeError("Incomplete hosted receiver inventory")
    return result, tuple(retired.values())


def require_retired(omega, retired):
    # The removed Build, implementation and test share one directory.
    # Reject also a dangling link or a substitute Build under that name.
    for name in retired:
        folder = (omega / name).parent
        if folder.parent.resolve(strict=True) != folder.parent:
            raise RuntimeError(f"Noncanonical receiver path {folder}")
        try:
            folder.lstat()
        except FileNotFoundError:
            continue
        raise RuntimeError(f"Retired saved Psi pipeline is present at {folder}")


def review(omega, sdk, *, report=False, hosted=False):
    baseline = pinned("PSISYNC-MANDATORY.sha256", BASELINE)
    inventory = pinned("PSISYNC-CLI-HOST.tsv", INVENTORY)
    sources = entries(baseline, inventory)
    if hosted:
        sources, retired = receiver_inputs(sources)
        require_retired(omega, retired)
    check_files(omega, sdk, sources)
    if report:
        psi_cli_packages.review(omega, sources, hosted=hosted)
        if hosted:
            print(f"hosted-cli unchanged=222 changed=57 retired={len(retired)} "
                  f"pinned={len(sources)}", flush=True)
    return Counter(group for group, _ in sources.values())


def historical_serial(omega):
    """Select a whole edition. Neither edition may borrow files from the other."""
    rows = pinned("PSISYNC-CLI-HOST.tsv", INVENTORY)
    _, group, digest, name = rows[120].split("\t")
    if group != "serial":
        raise RuntimeError("Unexpected serial admission predecessor")
    return sha256((omega / name).read_bytes()).hexdigest() == digest


def review_launch(omega):
    """Require both the receiver edition of the host audit and the Rust launch guard."""
    review(omega, omega / "source/library", hosted=True)
    rows = pinned("PSISYNC-CLI-LAUNCH.sha256", LAUNCH)
    sources = {}
    for line in rows:
        digest, name = line.split("  ")
        if (not name.startswith("source-rust/subsystems/") or name in sources
                or ".." in Path(name).parts or not re.fullmatch("[0-9a-f]{64}", digest)):
            raise RuntimeError("Invalid launch review")
        sources[name] = ("launch", digest)
    if len(sources) != 15:
        raise RuntimeError("Incomplete CLI launch review")
    check_files(omega, omega, sources)
    return len(sources)


def check_files(omega, sdk, sources):
    changed, missing = [], []
    if not sdk.is_absolute() or sdk.resolve(strict=True) != sdk:
        raise RuntimeError("Expected an absolute, non-aliased CLI SDK root")
    for name, (_, digest) in sources.items():
        path = (sdk / name.removeprefix("source/library/") if name.startswith("source/library/")
                else omega / name)
        try:
            if not path.is_file() or path.resolve(strict=True) != path:
                missing.append(name)
            elif sha256(path.read_bytes()).hexdigest() != digest:
                changed.append(name)
        except (OSError, RuntimeError):
            missing.append(name)
    if changed or missing:
        raise RuntimeError(f"Review the CLI host inputs: {(changed or missing)[0]} "
                           f"changed={len(changed)} unavailable={len(missing)}")


def check_output(result, *, hosted=False):
    """Require the Lean run to cover the exact review set, including its readers."""
    inventory = pinned("PSISYNC-CLI-HOST.tsv", INVENTORY)
    rows = [line.split("\t") for line in inventory]
    for group, expected in (("codec", CODEC), ("codegen", CODEGEN)):
        actual = {i for i, (_, label, _, _) in enumerate(rows, 1) if label == group}
        if actual != expected.keys():
            raise RuntimeError(f"Wrong hosted CLI {group} review set")
    controls = CODEC | CODEGEN | REFERENCES
    if hosted:
        # The old constant-only body is gone. Check its canonical caller
        # and the surviving saved-program regression at its new path.
        rows[169][3] = str(Path(rows[162][3]).with_name("saved_psi_pipeline_test.omg"))
        controls = {(170 if k == 169 else k): v for k, v in controls.items()}
        controls.update({164: 10, 167: 17, 190: 21})
    expected = [f"{i}\t{rows[i-1][3]}\t{n}" for i, n in controls.items()]
    if result.splitlines() != expected:
        raise RuntimeError("Incomplete hosted CLI output controls")
    print(f"hosted-cli codec={len(CODEC)} codegen={len(CODEGEN)} "
          f"references={len(REFERENCES)} rejected={sum(controls.values())}", flush=True)


def finish(counts, output):
    """Even a fully drained source queue supplies no execution authority."""
    pending = sum(counts[k] for k in OPEN)
    if not pending:
        check_output(output)
    checked = sum(counts[k] for k in REVIEWS)
    print(f"hosted-cli same={counts['same']} moved={counts['moved']} reviewed={checked} "
          f"pending={pending} support={counts['support']} execution=unverified", flush=True)
    if pending:
        detail = " ".join(f"{k}={counts[k]}" for k in sorted(OPEN))
        raise RuntimeError(f"Hosted CLI source review incomplete: {detail}")
    raise RuntimeError("Hosted CLI needs executable and installed-provider evidence")
