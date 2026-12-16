"""Check the limited Build grammar of the six moved host packages."""
from pathlib import Path
import re


# Each tuple counts source dependencies and registered test groups. The
# historical manifest identifies changed test bodies separately. No Build
# expression here may select a host, install a service or invoke a test.
PACKAGES = {
    "canonical_native_pipeline": (14, 4),
    "native_driver_full_native_pipeline": (20, 1),
    "native_driver_saved_psi_to_native": (13, 1),
    "backend_wasm": (6, 5),
    "psi_artifact_wire": (18, 25),
    "omega_interpreter": (51, 7),
}
HOSTED = {name: counts for name, counts in PACKAGES.items()
          if name != "native_driver_full_native_pipeline"}
HOSTED.update(canonical_native_pipeline=(14, 5), psi_artifact_wire=(19, 26),
              omega_interpreter=(51, 8))
DEPENDENCY = re.compile(
    r'(?:_|let foundation: DependencyRegistration) = Build::dependency\( ?builder, '
    r'\|dependency\|::from_source\(Source::Path \{ location: "((?:\.\./)*[a-zA-Z0-9_/-]+)" \}\) ?\)')
TEST = re.compile(
    r'_ = builder\.tests\.group::<\|(\w+)\|::\w+::run(?:, \|(\w+)\|::\w+)?>\(\)')
DISPATCH = ("let dispatch_tests: TestGroup = builder.tests.group::<|etest|::EngineTests::dispatch, "
            '|etest|::with_engine_bufs>(); TestGroup::tag(dispatch_tests, "psisync");')


def parse(text, packages=PACKAGES):
    source = " ".join(s for line in text.splitlines()
                      if (s := line.strip()) and not s.startswith("//"))
    head, sep, body = source.partition("machine build( builder: @mutable BuildPlan ) { ")
    if not sep or not body.endswith("; }"):
        raise RuntimeError("Unexpected host package Build entry")
    imports = {}
    for line in head.removesuffix(" ").removesuffix(";").split("; "):
        if line == "use {omega}/build/dependency.omg":
            name, alias = "dependency.omg", "dependency"
        elif match := re.fullmatch(r"use ([a-zA-Z0-9_/-]+_test\.omg) as (\w+)", line):
            name, alias = match.groups()
        else:
            raise RuntimeError(f"Unexpected host package import: {line}")
        if alias in imports or name in imports.values() or Path(name).is_absolute():
            raise RuntimeError(f"Ambiguous host package import: {line}")
        imports[alias] = name
    if imports.pop("dependency", None) != "dependency.omg":
        raise RuntimeError("Missing host dependency import")
    product, _, rest = body.partition("; ")
    match = re.fullmatch(r'builder\.product = BuildProduct::Package \{ name: "(\w+)" \}', product)
    if not match or (package := match[1]) not in packages:
        raise RuntimeError("Unreviewed host package product")
    groups, used, paths = 0, set(), set()
    if package == "omega_interpreter":
        if rest.count(DISPATCH) != 1 or imports.get("etest") != "engine_test.omg":
            raise RuntimeError("Changed interpreter dispatch test registration")
        rest = " ".join(rest.replace(DISPATCH, "").split())
        groups, used = 1, {"etest"}
    for line in rest.removesuffix(" }").removesuffix(";").split("; "):
        if dep := DEPENDENCY.fullmatch(line):
            path = dep[1]
            if path in paths or Path(path).is_absolute() or str(Path(path)) != path:
                raise RuntimeError(f"Invalid host package dependency: {path}")
            paths.add(path)
        elif test := TEST.fullmatch(line):
            groups += 1
            used.update(x for x in test.groups() if x)
        else:
            raise RuntimeError(f"Unexpected host package Build statement: {line}")
    if used != set(imports) or (len(paths), groups) != packages[package]:
        raise RuntimeError(f"Unexpected host package registrations: {package}")
    return package, paths, imports.values()


def review(omega, sources, *, hosted=False):
    packages = HOSTED if hosted else PACKAGES
    seen, registered = set(), set()
    root = omega / "source"
    for name, (group, _) in sources.items():
        if group != "package":
            continue
        build = omega / name
        package, deps, tests = parse(build.read_text(), packages)
        if package in seen:
            raise RuntimeError(f"Duplicate host package: {package}")
        seen.add(package)
        for path in deps:
            if not (build.parent / path).resolve().is_relative_to(root):
                raise RuntimeError(f"Host package path outside source: {path}")
        registered.update(str(Path(name).parent / t) for t in tests)
    fixtures = {name for name, (group, _) in sources.items() if group == "fixture"}
    if seen != set(packages) or not fixtures or fixtures - registered:
        raise RuntimeError("Incomplete host package or test inventory")
    print(f"hosted-cli packages={len(seen)} changed-fixtures={len(fixtures)} "
          f"dependencies={sum(n for n, _ in packages.values())} "
          f"test-groups={sum(n for _, n in packages.values())}", flush=True)
