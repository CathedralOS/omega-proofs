"""Resolve the theorem names referenced by the registered Omega ports."""
import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import PORTS


# These entries in verify.py name Omega specializations or groups of callers.
# Their Lean wrappers directly reference the upstream theorem on the right.
SPECIALIZATIONS = {
    "mul_left_comm.Bool": "mul_left_comm",
    "Eq.symm.Bool": "Eq.symm",
    "Eq.trans.Bool": "Eq.trans",
    "List.length_append.Bool": "List.length_append",
    "List.reverse_reverse.UInt64": "List.reverse_reverse",
    "List.reverse_reverse.instances": "List.reverse_reverse",
}


def report(inventories):
    targets = {port.name: SPECIALIZATIONS.get(port.name, port.name) for port in PORTS}
    if len(targets) != len(PORTS):
        raise ValueError("The registry contains duplicate port names")
    requested = set(targets.values())
    declarations = defaultdict(list)
    for path in inventories:
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                row = json.loads(line)
                for key in ("exported", "private"):
                    for name in requested.intersection(row[key]):
                        declarations[name].append((str(path), row["module"], key))

    ports = []
    unresolved = []
    for port in sorted(PORTS, key=lambda entry: entry.name):
        name = targets[port.name]
        locations = declarations[name]
        if port.inventory_module:
            locations = [row for row in locations if row[1] == port.inventory_module]
        if not locations:
            message = f"{name}: no matching theorem"
            if port.inventory_module:
                message += f" in {port.inventory_module}"
            elif port.mathlib_module:
                message += f" (supply the Mathlib inventory for the wrapper importing {port.mathlib_module})"
            unresolved.append(message)
            continue
        if len(locations) != 1:
            choices = ", ".join(f"{path} ({module})" for path, module, _ in locations)
            unresolved.append(f"{name}: ambiguous between {choices}")
            continue
        path, module, visibility = locations[0]
        ports.append({"port": port.name, "inventory": path, "module": module,
                      "upstream": name, "visibility": visibility, "specialization": port.name in SPECIALIZATIONS})
    if unresolved:
        raise ValueError("Cannot reconcile the registry:\n" + "\n".join(unresolved))

    counts = {key: len({port["upstream"] for port in ports if port["visibility"] == key})
              for key in ("exported", "private")}
    return {"registered_ports": len(ports),
            "distinct_upstream_declarations": len(requested),
            "distinct_by_visibility": counts,
            "specialized_entries": sum(row["specialization"] for row in ports),
            "ports": ports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventories", nargs="+", type=Path)
    try:
        print(json.dumps(report(parser.parse_args().inventories), indent=2, ensure_ascii=False))
    except (OSError, ValueError, KeyError) as error:
        sys.exit(str(error))
