"""Reproduce only the reviewed Linux console library in a new directory."""
import hashlib
from pathlib import Path
import sys


def stage(sdk, destination):
    example = Path(__file__).resolve().parent
    destination.mkdir()
    for manifest, prefix in (("support.sha256", Path()), ("inventory.sha256", Path("system"))):
        for row in (example / manifest).read_text().splitlines():
            digest, name = row.split()
            if Path(name).is_absolute() or ".." in Path(name).parts:
                raise ValueError(f"Invalid inventory name {name}")
            relative = prefix / name
            source = example / name if relative == Path("system/build.omg") else sdk / relative
            data = source.read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Review the library input {relative}")
            target = destination / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as out:
                out.write(data)


if __name__ == "__main__":
    _, library, output = sys.argv
    stage(Path(library), Path(output))
