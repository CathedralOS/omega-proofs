"""Check the construction of a single recursor induction hypothesis."""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from soundness.conversion.check import one, replace, require
from soundness.inductive.check import BLOB, RUST


def source_at(compiler):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if (
        git("rev-parse", "HEAD") != rev
        or git("rev-parse", rev + ":" + RUST) != BLOB
        or git("hash-object", "--path", RUST, RUST) != BLOB
    ):
        raise ValueError("the source differs from the reviewed inductive kernel")
    return (compiler / RUST).read_text(encoding="utf8")


def generate(src):
    body = one(
        src,
        r"pub\(crate\) fn reduce_recursor\(.*?-> Result<TermHandle, CoreError> \{(.*?)^\}",
    )
    require(body, "let params = &rec_args[..np];")
    require(
        body,
        "let j = rec_field.field_index; let r = rec_field.arg_binders.len(); let field_val = ctor_fields[j];",
    )
    levels = one(body, r"let inductive_levels = &rec_levels\[(.*?)\];")
    selectors = {
        "..recursor.inductive_level_arity as usize": "recLevels.take arity",
        "..": "recLevels",
    }
    refs = {
        "base_prefix": "recHead",
        "field_val": "field",
        "idx_template": "idx",
        "arg_dom": "dom",
        "ih": "ih",
        "inst_idx": "inst",
        "child": "child",
        "x_var": "v",
        "dom": "inst",
        "m": "m",
        "r": "r",
        "0": "0",
    }

    def ref(x):
        return refs[x.strip().removesuffix(" as u32")]

    def call(xs):
        return " ".join(
            f"(asU32 {ref(x)})" if x.strip().endswith(" as u32") else ref(x)
            for x in xs.split(",")
        )

    def app(call_pair):
        return "o.app " + " ".join(ref(x) for x in call_pair)

    core = one(
        body,
        r"(let mut subst_args = .*?)\n        result = arena.insert\(Term::Apply \{\s*function: result,\s*argument: ih,",
    )
    args = re.findall(r"subst_args.extend_from_slice\(([^;]+)\);", core)
    if len(args) != 2:
        raise ValueError("expected two argument slices")
    slices = {
        "params": "params",
        "&ctor_fields[..j]": "fields.take j",
        "&ctor_fields[..]": "fields",
    }
    (
        prefix,
        ii,
        idx,
        di,
        fn_i,
        arg_i,
        field,
        vr,
        fn_c,
        arg_c,
        fn_b,
        arg_b,
        rev,
        template,
        dd,
        ld,
        lb,
    ) = one(
        " ".join(core.split()),
        r"^let mut subst_args = Vec::with_capacity\(np \+ j\); subst_args.extend_from_slice\([^)]+\); subst_args.extend_from_slice\([^)]+\); "
        r"let mut ih = shift\(arena, ([^)]*)\); for &idx_template in (&rec_field\.index_args|rec_field\.index_args\.iter\(\)\.rev\(\)) \{ "
        r"let leveled = instantiate_levels\(arena, (\w+), inductive_levels\)\.map_err\(\|index\| \{ CoreError::UnboundLevelParameter \{ index, arity: recursor\.inductive_level_arity, \} \}\)\?; "
        r"let inst_idx = instantiate_under\(arena, leveled, (\w+), &subst_args\); ih = arena.insert\(Term::Apply \{ function: (\w+), argument: (\w+), \}\); \} "
        r"let mut child = shift\(arena, ([^)]*)\); for m in 0\.\.r \{ let x_var = arena.insert\(Term::Variable\((.*?) as u32\)\); "
        r"child = arena.insert\(Term::Apply \{ function: (\w+), argument: (\w+), \}\); \} ih = arena.insert\(Term::Apply \{ function: (\w+), argument: (\w+), \}\); "
        r"for \(m, &arg_dom\) in rec_field.arg_binders.iter\(\).enumerate\(\)(\.rev\(\))? \{ "
        r"let leveled = instantiate_levels\(arena, (\w+), inductive_levels\)\.map_err\(\|index\| \{ CoreError::UnboundLevelParameter \{ index, arity: recursor\.inductive_level_arity, \} \}\)\?; "
        r"let dom = instantiate_under\(arena, leveled, (\w+), &subst_args\); ih = arena.insert\(Term::Lambda \{ domain: (\w+), body: (\w+), \}\); \}$",
    )
    if template != "arg_dom":
        raise ValueError("unexpected domain template")
    tags = {
        "LEVELS": selectors[levels],
        "ARGS": " ++ ".join(slices[x] for x in args),
        "PREFIX_SHIFT": call(prefix),
        "FIELD_SHIFT": call(field),
        "INDEX_LIST": "f.indices" if ii.startswith("&") else "f.indices.reverse",
        "INDEX_TEMPLATE": ref(idx),
        "INDEX_DEPTH": ref(di),
        "DOMAIN_DEPTH": ref(dd),
        "VARIABLE": {"(r - 1 - m)": "r - 1 - m", "m": "m"}[vr],
        "INDEX_APP": app((fn_i, arg_i)),
        "CHILD_APP": app((fn_c, arg_c)),
        "FINAL_APP": "o.app "
        + {"ih": "indexed", "child": "child"}[fn_b]
        + " "
        + {"ih": "indexed", "child": "child"}[arg_b],
        "DOMAIN_LIST": "f.binders.zipIdx" + (".reverse" if rev else ""),
        "LAMBDA": f"o.lam {ref(ld)} {ref(lb)}",
    }
    text = (HERE / "Hypothesis.lean.in").read_text(encoding="utf8")
    for key, val in tags.items():
        text = replace(text, f"@@{key}@@", val)
    return text


def wrapped_body(src):
    helper = one(src, r"fn instantiate_under\(.*?-> TermHandle \{(.*?)^\}")
    compact = " ".join(helper.split())
    return one(
        compact,
        r"^if arguments.is_empty\(\) \{ return term; \} if depth == 0 \{ return instantiate\(arena, term, arguments\); \} "
        r"let dummy = arena.insert\(Term::Two\); let mut wrapped = term; for _ in 0\.\.depth \{ wrapped = arena.insert\(Term::Lambda "
        r"\{ domain: dummy, body: (wrapped|dummy), \}\); \} let mut result = instantiate\(arena, wrapped, arguments\); "
        r"for _ in 0\.\.depth \{ let Term::Lambda \{ body, \.\. \} = arena.get\(result\) else \{ "
        r'unreachable!\("instantiate preserves outer lambda binders"\); \}; result = body; \} result$',
    )


def check(lean, compiler, out):
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in subprocess.check_output(
        [lean, "--version"], text=True
    ):
        raise ValueError("unexpected Lean version")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src = source_at(compiler)
    env = dict(os.environ, LEAN_PATH=str(out))

    def run(name, code, *, compile=False, failure=None):
        file = out / (name + ".lean")
        file.write_text(code, encoding="utf8")
        cmd = [lean, "-DwarningAsError=true"]
        if compile:
            cmd += ["-o", str(out / (name + ".olean"))]
        p = subprocess.run(
            cmd + [file.name],
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf8",
            check=False,
        )
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf8")
        if failure:
            if (
                not p.returncode
                or "error:" not in report
                or not re.search(
                    re.escape(failure) + r"' depends on axioms: \[[^\]]*sorryAx", report
                )
            ):
                raise RuntimeError(f"{name}: expected {failure} to fail\n{report}")
        elif p.returncode or "sorryAx" in report:
            raise RuntimeError(report)
        return report

    def under(src):
        body = wrapped_body(src)
        tmpl = (HERE / "Under.lean.in").read_text(encoding="utf8")
        return replace(
            replace(tmpl, "@@WRAP_BODY@@", {"wrapped": "t", "dummy": "dummy"}[body]),
            "@@EMPTY@@",
            "some t",
        )

    report = run("Hypothesis", generate(src), compile=True)
    run(
        "Dependent",
        (HERE.parent / "dependent/Dependent.lean").read_text(encoding="utf8"),
        compile=True,
    )
    # Retain the original telescope definition and proof up to the separate tree-encoding module.
    telescope = (HERE.parent / "telescope/Instantiation.lean").read_text(
        encoding="utf8"
    )
    core = telescope.split("open Omega.TermSubstitution", maxsplit=1)[0]
    run(
        "TelescopeCore",
        replace(core, "import Plug", "import Dependent") + "\nend Omega.Telescope\n",
        compile=True,
    )
    report += run("Under", under(src), compile=True)
    for theorem in (
        "IotaHypothesis.individual_exact",
        "IotaHypothesis.first_bad_index",
        "IotaHypothesis.inner_domain_error_first",
        "IotaHypothesis.success_levels",
        "IotaHypothesis.success_exact",
        "IotaUnder.under_exact",
        "IotaUnder.under_typed",
        "IotaUnder.protects_two_binders",
    ):
        deps = (
            "propext" if theorem.endswith(".first_bad_index") else "propext, Quot.sound"
        )
        if f"'Omega.{theorem}' depends on axioms: [{deps}]" not in report.splitlines():
            raise RuntimeError(f"unexpected axiom report for {theorem}")
    controls = [
        (
            "WrongLevelSlice",
            "let inductive_levels = &rec_levels[..recursor.inductive_level_arity as usize];",
            "let inductive_levels = &rec_levels[..];",
        ),
        (
            "IncludeLaterFields",
            "subst_args.extend_from_slice(&ctor_fields[..j]);",
            "subst_args.extend_from_slice(&ctor_fields[..]);",
        ),
        (
            "ForgetPrefixLift",
            "shift(arena, base_prefix, 0, r as u32)",
            "shift(arena, base_prefix, 0, 0)",
        ),
        (
            "IndexDepth",
            "instantiate_under(arena, leveled, r, &subst_args)",
            "instantiate_under(arena, leveled, 0, &subst_args)",
        ),
        (
            "ReverseIndices",
            "for &idx_template in &rec_field.index_args",
            "for &idx_template in rec_field.index_args.iter().rev()",
        ),
        (
            "ForgetFieldLift",
            "shift(arena, field_val, 0, r as u32)",
            "shift(arena, field_val, 0, 0)",
        ),
        (
            "VariableOrder",
            "Term::Variable((r - 1 - m) as u32)",
            "Term::Variable(m as u32)",
        ),
        (
            "ChildAsFunction",
            "function: ih,\n            argument: child,",
            "function: child,\n            argument: ih,",
        ),
        (
            "ForwardLambdas",
            "rec_field.arg_binders.iter().enumerate().rev()",
            "rec_field.arg_binders.iter().enumerate()",
        ),
        (
            "DomainDepth",
            "instantiate_under(arena, leveled, m, &subst_args)",
            "instantiate_under(arena, leveled, r, &subst_args)",
        ),
    ]
    start = src.index("pub(crate) fn reduce_recursor(")
    end = src.index("pub fn declare_inductive_family(", start)
    for name, before, after in controls:
        changed = src[:start] + replace(src[start:end], before, after) + src[end:]
        run(name, generate(changed), failure="Omega.IotaHypothesis.individual_exact")
    changed = replace(src, "body: wrapped,", "body: dummy,")
    run("LoseWrappedBody", under(changed), failure="Omega.IotaUnder.under_exact")
    print(
        f"Induction hypothesis construction passed 8 Lean axiom checks and {len(controls) + 1} source controls.",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    p.add_argument("--out", type=Path, default=ROOT / ".out/iota-hypothesis")
    a = p.parse_args()
    check(a.lean, a.compiler, a.out)
