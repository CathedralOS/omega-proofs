"""Compose term-level universe instantiation with the global-constant typing rule."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.arena.check_arity import check as arity_check
from soundness.level_substitution.check import annotated as mapping
from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import KERNEL, term_layout
from soundness.remapping.check import annotated as worklist
from soundness.typing.check import annotated as typing
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def base(compiler, out, verus):
    model = mapping(compiler)
    leaf = typing(compiler)
    level = unique_match(model, r"(pub enum Level \{.*?^\})")
    leaf = replace_once(leaf, level, "")
    clone = unique_match(
        leaf, r"(impl Clone for Level \{\s*#\[verifier::external_body\].*?^\})"
    )
    leaf = replace_once(leaf, clone, "")
    arity_check(verus, compiler, out / "arity")
    arity = (
        (out / "arity/arity.rs")
        .read_text(encoding="utf-8")
        .split("proof fn pushed_level", 1)[1]
    )
    arity = "verus! { proof fn pushed_level" + arity
    wrapper = unique_match(
        leaf,
        r"(#\[verifier::external_body\]\nfn instantiate_levels\(.*?^\{ unimplemented!\(\) \})",
    )
    leaf = replace_once(leaf, wrapper, "@@INSTANTIATE@@")
    leaf = replace_once(
        leaf,
        "requires leaf_node(&node), represented(context,old(arena).repr@),",
        "requires leaf_node(&node), represented(context,old(arena).repr@), graph_ready(), represented_syntax(old(arena).repr@),",
    )
    leaf = replace_once(
        leaf,
        "                    } else { true }",
        """                    } else {
                        r.is_ok()==can_instantiate(&old(arena).repr@[d.ty],d.level_arity) &&
                        (r.is_err() ==> matches!(r,Err(CoreError::UnboundLevelParameter{index,arity})
                            if index>=d.level_arity && arity==d.level_arity))
                    }""",
    )
    # Expand Result::map_err so Verus sees the error payload as well as success.
    err = unique_match(
        leaf,
        r"(instantiate_levels\(arena, declaration.ty, &levels\)\.map_err\(\|index\| \{\s*CoreError::UnboundLevelParameter \{\s*index,\s*arity: declaration.level_arity,\s*\}\s*\}\))",
    )
    leaf = replace_once(
        leaf,
        err,
        err.replace(".map_err(|index| {", " {Ok(h)=>Ok(h), Err(index)=>Err(").replace(
            "})", ")}"
        ),
    )
    leaf = replace_once(
        leaf,
        "instantiate_levels(arena, declaration.ty, &levels) {",
        "match instantiate_levels(arena, declaration.ty, &levels) {",
    )
    bridge = (HERE.parent / "level_substitution/leaf_bridge.rs.in").read_text(
        encoding="utf-8"
    )
    return model + "\n" + leaf + "\n" + arity + "\n" + bridge


def tree(compiler):
    rust = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    layout = unique_match(rust, r"\nterm_layout! \{(.*?)\n\}")
    edges = []
    for kind, fields in re.findall(r"(\w+) \{ ([^\n}]+) \}", layout):
        pairs = re.findall(r"(\w+): (\d+)", fields)
        edges.append(
            "Term::"
            + kind
            + "{"
            + ",".join(f for f, _ in pairs)
            + "}=>seq!["
            + ",".join(f"({f},{n}u32)" for f, n in pairs)
            + "],"
        )
    enum, _ = term_layout(compiler)
    names = re.findall(r"^    (\w+)(\([^\n]+\)| \{)?[,\n]", enum, re.MULTILINE)
    if len(names) != 26 or len(edges) != 18:
        raise ValueError("Review term variants and child fields")
    tags = "\n".join(
        "Term::"
        + k
        + ("{..}" if f == " {" else "(_)" if f else "")
        + "=>"
        + str(i)
        + "nat,"
        for i, (k, f) in enumerate(names)
    )
    s = (HERE / "tree.rs.in").read_text(encoding="utf-8")
    return replace_once(
        replace_once(s, "@@EDGES@@", "\n".join(edges)), "@@TAGS@@", tags
    )


def leaves(compiler):
    rust = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf-8")
    sort = unique_match(
        rust, r"\(Self::Levels \{ arguments \}, (Term::Sort\(sort\))\) =>"
    )
    sortbody = unique_match(
        rust,
        r"\(Self::Levels \{ arguments \}, Term::Sort\(sort\)\) => (\{.*?^            \})",
    )
    sortbody = sortbody.replace(
        "old_level.parameter_arity()", "old_level.parameter_arity(Ghost(0))"
    ).replace(
        "return Ok(term);",
        "proof {closed_tree(&syntax(h),args@);}\n                    return Ok(h);",
    )
    sortbody = replace_once(
        sortbody,
        "let level = instantiate_level(&old_level, arguments)?;",
        "proof {substitution_agrees(&old_level,args@); error_index(&old_level,args@);}\n                let level = instantiate_level(&old_level, args)?;",
    )
    sortbody = sortbody.replace("arena.insert(", "insert_atom(")
    constbody = unique_match(
        rust,
        r"Self::Levels \{ arguments \},\s*Term::Constant \{\s*declaration,\s*levels,\s*\},\s*\) => (\{.*?^            \})",
    )
    constbody = replace_once(
        constbody,
        "levels.iter().all(|level| level.parameter_arity() == 0)",
        "all_closed(levels)",
    )
    constbody = replace_once(
        constbody,
        "return Ok(term);",
        "proof {closed_tree(&syntax(h),args@);}\n                    return Ok(h);",
    )
    collect = unique_match(
        constbody,
        r"(levels\s*\.iter\(\)\s*\.map\(\|level\| instantiate_level\(level, arguments\)\)\s*\.collect::<Result<Vec<_>, _>>\(\)\?)",
    )
    constbody = replace_once(
        constbody, collect, "instantiate_arguments(levels,args)?"
    ).replace("arena.insert(", "insert_atom(")
    skip = unique_match(
        rust,
        r"Self::Levels \{ \.\. \} => (arena\.has_level_params\(term\) == Some\(false\)),",
    )
    depth = unique_match(
        rust, r"Self::Levels \{ \.\. \} \| Self::Constants \{ \.\. \} => (\d+),"
    )
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    flag = unique_match(term, r"let has_level_params = match &term \{(.*?)^        \};")
    sortflag = unique_match(flag, r"Term::Sort\(sort\) => Some\(([^\n]*)\),")
    if (
        "Some(levels.iter().any(|level| level.parameter_arity() > 0))" not in flag
        or "Some(has || self.has_level_params(child)?)" not in flag
    ):
        raise ValueError("Review the level flag's iterator folds")
    flags = replace_once(
        (HERE / "flags.rs.in").read_text(),
        "@@SORT_FLAG@@",
        sortflag.replace("parameter_arity()", "parameter_arity(Ghost(0))"),
    )
    fallback = unique_match(rust, r"^            (_ => Ok\(term\)),")
    s = (HERE / "leaf.rs.in").read_text(encoding="utf-8")
    for k, v in {
        "SORT_ARM": sort + "=>" + sortbody,
        "CONSTANT_ARM": "Term::Constant{declaration,levels}=>" + constbody,
        "FLAGS": flags,
        "FALLBACK": fallback.replace("Ok(term)", "Ok(h)"),
        "SKIP": skip.replace("arena.has_level_params(term)", "summary(h)"),
        "CHILD_SCOPE": depth,
    }.items():
        s = replace_once(s, "@@" + k + "@@", v)
    return s


def rebuild(verus, compiler, out):
    from soundness.reduction.check_rebuild import check as check_rebuild

    check_rebuild(verus, compiler, out / "rows")
    projected = (out / "rows/rebuild.rs").read_text(encoding="utf-8")
    body = unique_match(
        projected, r"(let mut next = children.iter\(\);.*?^            \})"
    )
    # A fieldful row always has at least one child. The clone fallback is unreachable here.
    body = replace_once(body, "=> self.clone(),", "=> unreachable!(),")
    return replace_once((HERE / "rebuild.rs.in").read_text(), "@@REBUILD_BODY@@", body)


def prepare(compiler, out, verus):
    code = worklist(compiler)
    start = code.index("// Each run fixes")
    end = code.index("// Execute the remaining")
    code = code[:start] + "@@TREE@@\n" + code[end:]
    primitive = unique_match(
        code, r"(#\[verifier::external_body\]\nfn rebuild\(.*?^\{unimplemented!\(\)\})"
    )
    code = replace_once(code, primitive, "@@REBUILD@@")
    first = code.index("#[verifier::external_body]\nfn preserves")
    end = code.index("@@REBUILD@@", first)
    code = code[:first] + "@@LEAVES@@\n" + code[end:]
    code = (
        code.replace("type TermHandle = u64;", "")
        .replace("Seq<int>", "Seq<V>")
        .replace("Seq::<int>", "Seq::<V>")
        .replace("goal:int", "goal:V")
        .replace("g:int", "g:V")
    )
    for name in [
        "wanted",
        "parts",
        "completes",
        "entered",
        "start_finish",
        "cache_ok",
        "record",
    ]:
        code = re.sub(r"(?<!fn )\b" + name + r"\(", name + "(a,", code)
        code = code.replace("fn " + name + "(", "fn " + name + "(a:Seq<Level>,")
    code = replace_once(code, "@@REBUILD@@", rebuild(verus, compiler, out))
    code = code.replace("preserves(", "preserves(args,").replace(
        "leaf(term,scope)", "leaf(args,term,scope)"
    )
    code = replace_once(
        code, "fn remap(root:", "#[verifier::rlimit(35)]\nfn remap(args:&[Level],root:"
    )
    code = replace_once(
        code,
        "requires compositional(),",
        "requires shape(),sound_flags(flags()),args.len()<=u32::MAX,",
    )
    code = replace_once(
        code,
        "ensures r matches Ok(out) ==> meaning(out)==wanted(a,root,scope),",
        "ensures r matches Ok(out) ==> meaning(out)==wanted(args@,root,scope),r matches Err(index) ==> index>=args.len(),",
    )
    code = replace_once(
        code,
        "    if preserves(args,root",
        "    let ghost a=args@;\n    if preserves(args,root",
    )
    code = replace_once(
        code,
        "let result=if changed",
        "proof {branch(a,term,scope);}\n                let result=if changed",
    )
    code = replace_once(
        code,
        "ensures r matches Ok(out) ==> meaning(out)==wanted(args@,root,scope),",
        "ensures r.is_ok()==can_instantiate(&syntax(root),args.len() as u32),r matches Ok(out) ==> meaning(out)==wanted(args@,root,scope),",
    )
    code = replace_once(
        code,
        "        entered(a,empty,",
        "        safe_push(a,root,empty,Work::Enter{term:root,scope});\n        entered(a,empty,",
    )
    code = replace_once(
        code,
        "invariant hash_map_inv(&mapped),",
        "invariant safe(a,root,pending@),hash_map_inv(&mapped),",
    )
    code = replace_once(
        code,
        "proof {push_cost(pending@,work,cost);}",
        "proof {push_cost(pending@,work,cost);safe_pop(a,root,pending@,work);}",
    )
    code = replace_once(
        code,
        "                    pending.push(Work::Finish",
        "                    proof {safe_push(a,root,pending@,Work::Finish{term,scope});}\n                    pending.push(Work::Finish",
    )
    code = replace_once(
        code,
        "invariant n<=slots.len(),\n                            completes(",
        "invariant n<=slots.len(),safe(a,root,pending@),\n                            completes(",
    )
    code = replace_once(
        code,
        "let (child,binders)=slots[n];",
        "let (child,binders)=slots[n];\n                        proof {allowed_child(a,root,term,scope,n as int);}",
    )
    code = replace_once(
        code,
        "pending.push(Work::Enter{term:child,scope:d});",
        "proof {safe_push(a,root,pending@,Work::Enter{term:child,scope:d});}\n                        pending.push(Work::Enter{term:child,scope:d});",
    )
    code = replace_once(
        replace_once(code, "@@TREE@@", tree(compiler)), "@@LEAVES@@", leaves(compiler)
    )
    source = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf-8")
    call = unique_match(
        source,
        r"pub fn instantiate_levels\(.*?\) -> Result<TermHandle, u32> \{\s*(remap\(arena, term, 0, Remapping::Levels \{ arguments \}\))\s*\}",
    )
    forward = call.replace(
        "remap(arena, term, 0, Remapping::Levels { arguments })",
        "remap(args,ty,0,Ghost(costs()))",
    )
    wrapped = """fn instantiate_levels(arena:&mut TermArena,ty:TermHandle,args:&[Level])->(r:Result<TermHandle,u32>)
    requires old(arena).repr@.contains_key(ty),represented_syntax(old(arena).repr@),graph_ready(),args.len()<=u32::MAX,
    ensures r.is_ok()==can_instantiate(&old(arena).repr@[ty],args.len() as u32),r matches Ok(out) ==> final(arena).repr@.contains_key(out) &&
        can_instantiate(&old(arena).repr@[ty],args.len() as u32) && final(arena).repr@[out]==subst(&old(arena).repr@[ty],args@),
        r matches Err(index) ==> index>=args.len(),
{
    proof {ranked_syntax();}
    let result=@@FORWARD@@?;
    proof {arena.repr=Ghost(arena.repr@.insert(result,syntax(result)));}
    Ok(result)
}
"""
    extras = """verus! {
@@RANK@@
spec fn graph_ready()->bool {shape() && sound_flags(flags()) && obeys_key_model::<Key>()}
spec fn represented_syntax(m:Map<TermHandle,Expr>)->bool {forall|h:TermHandle| m.contains_key(h) ==> #[trigger] m[h]==syntax(h)}
}
"""
    joint = replace_once(
        base(compiler, out, verus),
        "@@INSTANTIATE@@",
        wrapped.replace("@@FORWARD@@", forward),
    )
    return (
        joint
        + "\n"
        + re.sub(r"\bWork\b", "TermWork", code.replace("push_cost(", "term_push_cost("))
        + "\n"
        + extras.replace("@@RANK@@", (HERE / "rank.rs.in").read_text())
    )


def refused(verus, out, name, function, code, old, new, diagnostic):
    source = out / (name + ".rs")
    source.write_text(replace_once(code, old, new), encoding="utf-8")
    result = subprocess.run(
        [
            verus,
            "--crate-type=lib",
            "--verify-root",
            "--verify-function",
            function,
            source,
        ],
        check=False,
        capture_output=True,
        text=True,
    )
    report = result.stdout + result.stderr
    (out / (name + ".log")).write_text(report, encoding="utf-8")
    if (
        result.returncode == 0
        or "verification results:: 0 verified, 1 errors (partial verification"
        not in report
        or diagnostic not in report
        or "resource limit" in report
    ):
        raise RuntimeError(f"{name} failed outside its intended obligation:\n{report}")


def public_case(compiler, out):
    import shutil

    import verify

    receiver = HERE.parents[1] / "receiver"
    sandbox = out / "public"
    sandbox.mkdir(parents=True, exist_ok=True)
    manifest = (
        (receiver / "Cargo.toml")
        .read_text()
        .replace("../.omega/", compiler.resolve().as_posix() + "/")
    )
    (sandbox / "Cargo.toml").write_text(
        manifest + '\n[[example]]\nname="term_levels"\npath="cases.rs"\n',
        encoding="utf-8",
    )
    shutil.copyfile(receiver / "Cargo.lock", sandbox / "Cargo.lock")
    shutil.copyfile(HERE / "cases.rs", sandbox / "cases.rs")
    report = verify.run(
        [
            "mbx",
            "run",
            "--quiet",
            "--locked",
            "--manifest-path",
            sandbox.resolve() / "Cargo.toml",
            "--target-dir",
            receiver / "target",
            "--example",
            "term_levels",
        ],
        cwd=compiler,
    )
    (out / "public.log").write_text(report, encoding="utf-8")
    if "missing formal and actual rejected" not in report:
        raise RuntimeError(report)


def check(verus, compiler, out):
    from soundness.levels.check_rust import VERUS

    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([verus, "--version"], text=True)
    if not any(line.strip() == f"Version: {VERUS}" for line in version.splitlines()):
        raise ValueError(f"Expected Verus {VERUS}")
    subprocess.run(
        [
            "git",
            "-C",
            compiler,
            "diff",
            "--quiet",
            "HEAD",
            "--",
            *(
                KERNEL / file
                for file in ("term.rs", "substitution.rs", "typing.rs", "signature.rs")
            ),
        ],
        check=True,
    )
    code = prepare(compiler, out, verus)
    verify_case(verus, out, "term_levels", code)
    controls = [
        (
            "change_sort",
            "leaf",
            "Sort::Strict(_) => Sort::Strict(level),",
            "Sort::Strict(_) => Sort::Type(level),",
            "postcondition not satisfied",
        ),
        (
            "change_declaration",
            "leaf",
            "let declaration = *declaration;",
            "let declaration = 0;",
            "postcondition not satisfied",
        ),
        (
            "repeat_first_level",
            "instantiate_arguments",
            "instantiate_level(&levels[i],args)?",
            "instantiate_level(&levels[0],args)?",
            "postcondition not satisfied",
        ),
        (
            "skip_unknown",
            "preserves",
            "summary(h) == Some(false)",
            "summary(h) != Some(true)",
            "assertion failed",
        ),
        (
            "ignore_child_flag",
            "compute_flag",
            "found=found || summary(child)?;",
            "found=found || false;",
            "assertion failed",
        ),
        (
            "reuse_unmapped_child",
            "remap",
            "let result=if changed {",
            "let result=if false {",
            "assertion failed",
        ),
        (
            "wrong_formal_index",
            "infer_leaf_type",
            "CoreError::UnboundLevelParameter {\n                    index,\n                    arity: declaration.level_arity,",
            "CoreError::UnboundLevelParameter {\n                    index: 0,\n                    arity: declaration.level_arity,",
            "postcondition not satisfied",
        ),
    ]
    for name, function, old, new, diagnostic in controls:
        refused(verus, out, name, function, code, old, new, diagnostic)
    public_case(compiler, out)
    print(
        f"Global leaf typing and term-level universe substitution passed. Verus refused {len(controls)} mutations. The public kernel preserved a shared DAG and rejected both missing parameters.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument(
        "--out", type=Path, default=HERE.parents[1] / ".out" / "term_levels"
    )
    args = parser.parse_args()
    check(args.verus, HERE.parents[1] / ".omega", args.out)
