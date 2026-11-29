"""Project the pinned Rust Empty inference and conversion arms into the extended typing proof."""
import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.closure.check_rust import compact, exact, unique
from soundness.formation_levels.check import source
from soundness.key_table.check import PSICORE
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def project(typing, wire):
    # The code between capture sites includes the sequencing, result tags and
    # failure returns. Changed control flow must be reviewed before projecting it.
    text = compact(typing)
    tags = {}
    exact(wire, """$($u_tag => Term::$u_var,)* $($h_tag => { $(let $field = child(reader)?;)+
        Term::$h_var { $($field),+ } })*""")
    tags["EMPTY_TAG"] = unique(wire, r"(\d+)\s*=>\s*Empty\s*\]")
    tag, first, second = unique(wire, r"(\d+)\s*=>\s*EmptyElim\s*\{\s*(\w+),\s*(\w+)\s*\}")
    if {first, second} != {"ty", "scrutinee"}:
        raise ValueError("Review the EmptyElim wire fields")
    fields = {first: "first", second: "second"}
    tags.update(ELIM_TAG=tag, WIRE_TARGET=fields["ty"], WIRE_SCRUT=fields["scrutinee"])
    kind, level = unique(text, r"Term::Empty=>Ok\(arena.insert\(Term::Sort\(Sort::(Strict|Type)\(Level::Constant\(([0-9]+)\)\)\)\)\),")
    tags["EMPTY_KIND"] = {"Strict": "strict", "Type": "relevant"}[kind]
    tags["EMPTY_LEVEL"] = level
    name = r"(ty|scrutinee)"
    saved = r"(ty(?::(?:ty|scrutinee))?),(scrutinee(?::(?:ty|scrutinee))?)"
    target, scrutinee, first = unique(text,
        r"Term::EmptyElim\{ty,scrutinee\}=>\{pending.push\(Pending::EmptyTarget\{" + saved +
        r"\}\);current=Operation::Infer\(" + name + r"\);continue;\}")
    tags.update(SAVED_TARGET=target.split(":")[-1], SAVED_SCRUT=scrutinee.split(":")[-1], FIRST=first)
    target, returned, term, expected = unique(text,
        r"Pending::EmptyTarget\{ty,scrutinee\}=>\{inferred_sort\(arena,&context," + name +
        r",inferred,budget\)\?;letempty=arena.insert\(Term::Empty\);pending.push\(Pending::ReturnType\{(ty(?::(?:ty|scrutinee))?)\}\);"
        r"current=Operation::Check\{term:" + name + r",expected:(empty|ty|scrutinee),\};break;\}")
    local = {"ty": "savedType", "scrutinee": "savedScrutinee", "empty": "op.empty"}
    tags.update(SORTED=local[target], RETURNED=local[returned.split(":")[-1]], CHECKED=local[term], EXPECTED=local[expected])
    exact(typing, "Some(frame) => { let mut inferred = value.require_inferred(); match frame {")
    exact(typing, "Some(Pending::ReturnType { ty }) => { value.require_checked(); value = JudgmentValue::Inferred(ty); }")
    exact(typing, "let head = weak_head_normalize(arena, context.signature(), inferred, budget)?; match arena.get(head) { Term::Sort(sort) => Ok(sort), _ => Err(CoreError::NotASort { term, actual_type: head, }), }")
    pair = r"(lt|rt|ls|rs),(lt|rt|ls|rs)"
    fields = unique(text,
        r"\(Term::EmptyElim\{ty:lt,scrutinee:ls,\},Term::EmptyElim\{ty:rt,scrutinee:rs,\},\)=>type_comparison\(terms\(" +
        pair + r"\),TypeTail::Empty\{scrutinees:terms\(" + pair + r"\),\},retained,\),")
    tags.update(zip(("TYPE_LEFT", "TYPE_RIGHT", "SCRUT_LEFT", "SCRUT_RIGHT"), fields, strict=True))
    exact(typing, "fn type_comparison(types: Terms, tail: TypeTail, retained: Retention<'_>) -> Step<'_> { infer(types.left, Work::TypeSort { types, tail, retained, },) }")
    exact(typing, "Self::TypeSort { types, tail, retained, } => { let sort = inferred_sort(arena, context, types.left, value.require_inferred(), budget,)?; let shared = arena.insert(Term::Sort(sort)); let next = match tail { TypeTail::Return => None, tail => Some(Self::TypesCompared { tail, retained }), }; compare(types.at(shared, retained), next) }")
    exact(typing, "Self::TypesCompared { tail, retained } => { if !value.require_converted() { return Ok(Step::Complete(false)); } match tail {")
    exact(typing, "TypeTail::Empty { scrutinees } => { let empty = arena.insert(Term::Empty); compare(scrutinees.at(empty, retained), None) }")
    tags["COMPARE_AT"] = "op.empty"
    template = (HERE / "EmptyDispatch.lean.in").read_text(encoding="utf8")
    if set(re.findall(r"@@([A-Z_]+)@@", template)) != set(tags):
        raise ValueError("Review Empty projection fields")
    return re.sub(r"@@([A-Z_]+)@@", lambda m: tags[m[1]], template)


def check(lean, compiler, out, module_dirs):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean commit {LEAN_COMMIT}")
    _, typing = source(compiler)
    blob = "28f37f812b8ffa50423f5a3af51187543a498b80"
    for args in (["rev-parse", "HEAD:" + PSICORE.as_posix()], ["hash-object", "--path", PSICORE, PSICORE]):
        if subprocess.check_output(["git", "-C", compiler, *args], text=True).strip() != blob:
            raise ValueError("Review the term row decoder")
    wire = (compiler / PSICORE).read_text(encoding="utf8")
    base = (ROOT / "soundness/formation_typing/DependentRules.lean").read_text(encoding="utf8")
    ordinary = base.split("→ Claim n → Prop where\n", 1)[1].split("\ntheorem of_typing", 1)[0].strip()
    lifted = ordinary.replace("Derivation u (.ext Γ A)", "Rules u s.under (.ext Γ A)").replace("Derivation u Γ", "Rules u s Γ")
    primitive = (HERE / "PrimitiveEmpty.lean").read_text(encoding="utf8")
    if lifted != primitive.split("→ Claim n → Prop where\n", 1)[1].split("  | primitive :", 1)[0].strip():
        raise ValueError("Core typing and equality rules have changed")

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(Path(p).resolve()) for p in [out, *module_dirs]))

    def run(name, body, reports, failure=None):
        path = out / (name + ".lean")
        path.write_text(body, encoding="utf8")
        p = subprocess.run([lean, "-DwarningAsError=true", "-o", name + ".olean", path.name],
                           cwd=out, env=env, capture_output=True, encoding="utf8")
        log = p.stdout + p.stderr
        (out / (name + ".log")).write_text(log, encoding="utf8")
        if failure is not None:
            if not p.returncode or not re.search(r"'" + re.escape(failure) + r"' depends on axioms: \[[^\]]*\bsorryAx\b", log):
                raise RuntimeError(f"{name} did not fail at {failure}:\n{log}")
            return
        expected = []
        for word in reports.split():
            ax = "propext, Classical.choice, Quot.sound" if word.startswith("*") else "propext, Quot.sound" if word.startswith("+") else "propext"
            expected.append(f"'Omega.PrimitiveEmpty.{word.lstrip('+*')}' depends on axioms: [{ax}]")
        if p.returncode or log.splitlines() != expected:
            raise RuntimeError(f"{name} failed its check:\n{log}")

    run("PrimitiveEmpty", primitive, "*fundamental of_ordinary +initial *no_witness open_elimination nested_elimination")
    run("EmptySyntax", (HERE / "EmptySyntax.lean").read_text(encoding="utf8"), "+read_lower +lower_injective *no_closed_empty")
    run("EmptySubstitution", (HERE / "EmptySubstitution.lean").read_text(encoding="utf8"),
        "lower_rename lower_substitute lower_plug source_beta")
    run("EmptyDispatch", project(typing, wire), "Dispatch.infer_trace +Dispatch.compare_trace Dispatch.leaf_typed Dispatch.infer_typed Dispatch.decoded_inference *Dispatch.closed_elimination_refused +Dispatch.compare_typed")
    for name, old, new, theorem in (
        ("CheckTarget", "term: scrutinee,\n                                    expected: empty,",
         "term: ty,\n                                    expected: empty,", "infer_trace"),
        ("ReturnScrutinee", "pending.push(Pending::ReturnType { ty });\n                                current = Operation::Check",
         "pending.push(Pending::ReturnType { ty: scrutinee });\n                                current = Operation::Check", "infer_trace"),
        ("SwapScrutinees", "TypeTail::Empty {\n                        scrutinees: terms(ls, rs),",
         "TypeTail::Empty {\n                        scrutinees: terms(rs, ls),", "compare_trace"),
    ):
        if typing.count(old) != 1:
            raise ValueError(f"Review mutation site {name}")
        run(name, project(typing.replace(old, new), wire), "", "Omega.PrimitiveEmpty.Dispatch." + theorem)
    old = "22 => EmptyElim { ty, scrutinee }"
    if wire.count(old) != 1:
        raise ValueError("Review the wire-field control")
    swapped = wire.replace(old, "22 => EmptyElim { scrutinee, ty }")
    run("SwapFields", project(typing, swapped), "", "Omega.PrimitiveEmpty.Dispatch.decoded_inference")
    print("Verified primitive Empty, its eliminator, wire rows, inference and head comparison. Four Rust mutations failed their named theorems.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out" / "primitive-empty")
    parser.add_argument("--module-path", type=Path, action="append", required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.module_path)
