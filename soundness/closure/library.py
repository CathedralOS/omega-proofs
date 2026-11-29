"""Import the checked closure declarations without the standalone benchmark main."""

from pathlib import Path


def core_source():
    source = Path(__file__).with_name("Closure.lean").read_text(encoding="utf-8")
    end = "end Omega.Closure"
    if source.count(end) != 1:
        raise ValueError("Expected one closure namespace")
    return source.split(end)[0] + end + "\n"
