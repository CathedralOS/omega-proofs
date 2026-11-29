"""Read normal and unwinding edges of rustc's unoptimized driver MIR."""

from collections import defaultdict
import os
import re
import subprocess
import tempfile

from soundness.levels.check_equality import RUST


def compile_mir(compiler):
    with tempfile.TemporaryFile() as output:
        subprocess.run(
            [
                "mbx",
                "rustc",
                "-p",
                "mathematical-kernel",
                "--lib",
                "--",
                "-Zmir-opt-level=0",
                "-Zunpretty=mir",
            ],
            cwd=compiler,
            env=dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST),
            stdout=output,
            check=True,
        )
        output.seek(0)
        return output.read().decode("utf8").replace("\r\n", "\n")


def only(items, description):
    items = list(items)
    if len(items) != 1:
        raise ValueError(f"Expected one {description}, found {items[:6]}")
    return items[0]


def driver_body(mir):
    return only(
        re.findall(r"^fn (drive_in_context\(.*?^\})$", mir, re.M | re.S),
        "compiled driver",
    )


class Graph:
    def __init__(self, source):
        self.blocks = {}
        self.edges = {}
        self.cleanup = set()
        self.defs = defaultdict(set)
        header, tail = source.split("\n    bb0: {", 1)
        self.header = header
        blocks = re.compile(
            r"^    bb(\d+)( \(cleanup\))?: \{\n(.*?)^    \}$", re.M | re.S
        )
        body = "    bb0: {" + tail
        if blocks.sub("", body).strip() != "}":
            raise ValueError("Unsupported content in MIR block list")
        for match in blocks.finditer(body):
            pc = int(match[1])
            if pc in self.blocks:
                raise ValueError(f"Duplicate MIR block bb{pc}")
            if match[2]:
                self.cleanup.add(pc)
            lines = tuple(line.strip() for line in match[3].splitlines())
            self.blocks[pc] = lines
            self.edges[pc] = self.successors(lines[-1])
            for line in lines:
                assign = re.fullmatch(r"(_\d+) = (.*?)(?: -> .*)?;", line)
                if assign:
                    self.defs[assign[1]].add(assign[2])
        if set(self.blocks) != set(range(len(self.blocks))):
            raise ValueError("MIR block missing or duplicated")
        self.normal = set(self.blocks) - self.cleanup
        for pc, edges in self.edges.items():
            for label, dst in edges.items():
                if dst not in self.blocks or (dst in self.cleanup) != (
                    pc in self.cleanup or label == "unwind"
                ):
                    raise ValueError(
                        f"Unexpected MIR cleanup edge bb{pc} {label} bb{dst}"
                    )
            if pc in self.cleanup and self.blocks[pc][-1] == "return;":
                raise ValueError("An unwind can return a judgment")

    @staticmethod
    def successors(terminator):
        if terminator in {"return;", "resume;", "unreachable;"} or terminator.endswith(
            " -> unwind continue;"
        ):
            return {}
        if m := re.fullmatch(r"goto -> bb(\d+);", terminator):
            return {"goto": int(m[1])}
        if m := re.fullmatch(
            r"_\d+ = (?:(?:[\w:]+::)?panic\w*)\(.*\) -> bb(\d+);", terminator
        ):
            return {"unwind": int(m[1])}
        if " -> [" not in terminator:
            raise ValueError(f"Unsupported MIR terminator {terminator}")
        fields = terminator.split(" -> [", 1)[1].removesuffix("];").split(", ")
        edges = {}
        for field in fields:
            if field in {
                "unwind continue",
                "unwind terminate(cleanup)",
                "unwind unreachable",
            }:
                continue
            m = re.fullmatch(r"(return|success|unwind|otherwise|\d+): bb(\d+)", field)
            if m is None or m[1] in edges:
                raise ValueError(f"Unsupported MIR successor {field}")
            edges[m[1]] = int(m[2])
        return edges

    def find(self, needle):
        return only(
            (pc for pc in self.normal if any(needle in x for x in self.blocks[pc])),
            needle,
        )

    def binding(self, source_name):
        return only(
            re.findall(rf"debug {source_name} => (_\d+);", self.header), source_name
        )

    def targets(self, pc):
        return [dst for label, dst in self.edges[pc].items() if label != "unwind"]

    def origin(self, expr):
        """Follow compiler temporaries with a single defining expression."""
        expr = re.sub(r"^(?:(?:no_retag )?(?:move|copy) |&(?:mut )?)+", "", expr)
        if re.fullmatch(r"_\d+", expr):
            defs = self.defs[expr]
            if len(defs) == 1:
                return self.origin(next(iter(defs)))
        if m := re.fullmatch(r"\(\*(.*)\)", expr):
            return self.origin(m[1])
        return expr

    def result_class(self, pc):
        writes = [line for line in self.blocks[pc] if line.startswith("_0 = ")]
        if not writes:
            return None
        line = only(writes, f"write to return slot in bb{pc}")
        if "Result::<JudgmentValue, CoreError>::Ok(" in line:
            return "ok"
        if (
            "Result::<JudgmentValue, CoreError>::Err(" in line
            or "<Result<JudgmentValue, CoreError> as FromResidual<Result<!, CoreError>>>::from_residual("
            in line
        ):
            return "error"
        raise ValueError(f"Unknown producer of driver result in bb{pc}: {line}")

    def walk(self, start, boundary, choose=None):
        """All first boundaries, without a path length bound."""
        work = [start]
        seen = set()
        found = set()
        while work:
            pc = work.pop()
            if pc in seen:
                continue
            seen.add(pc)
            result = boundary(pc)
            if result is not None:
                found.add(result)
                continue
            destinations = choose(pc) if choose else None
            if destinations is None:
                destinations = self.targets(pc)
            if not destinations and self.blocks[pc][-1] == "return;":
                raise ValueError(f"Unaccounted returning path from bb{start}")
            work.extend(destinations)
        return found
