"""Reconcile the hosted CLI review with the fixed Construction input set."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from . import psi_cli_packages


SOURCE = Path(__file__).resolve().parent
BASELINE = "c97159e04b8a59eacd2cc3192d7611e5082d327d31904b244108d367ab0cf575"
INVENTORY = "3f8ad024abf0b51fa75a3dd729a135cbe9534174d9c3fe3ebf1f94d0dfff98d2"
REVIEWS = {"imports", "retired", "provision", "serial", "storage", "receiver", "publication",
           "package", "fixture", "inspection", "restriction"}
OPEN = {"pending-codegen", "pending-codec", "pending-lowering", "pending-interpreter"}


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


def review(omega, sdk, *, report=False):
    baseline = pinned("PSISYNC-MANDATORY.sha256", BASELINE)
    inventory = pinned("PSISYNC-CLI-HOST.tsv", INVENTORY)
    sources = entries(baseline, inventory)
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
    if report:
        psi_cli_packages.review(omega, sources)
    return Counter(group for group, _ in sources.values())


def finish(counts):
    """Even a fully drained source queue supplies no execution authority."""
    pending = sum(counts[k] for k in OPEN)
    checked = sum(counts[k] for k in REVIEWS)
    print(f"hosted-cli same={counts['same']} moved={counts['moved']} reviewed={checked} "
          f"pending={pending} support={counts['support']} execution=unverified", flush=True)
    if pending:
        detail = " ".join(f"{k}={counts[k]}" for k in sorted(OPEN))
        raise RuntimeError(f"Hosted CLI source review incomplete: {detail}")
    raise RuntimeError("Hosted CLI needs executable and installed-provider evidence")
