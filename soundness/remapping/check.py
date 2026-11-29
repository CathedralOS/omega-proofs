"""Verify the scoped enter/finish worklist of the pinned kernel."""

import re
import subprocess
from pathlib import Path

from soundness.levels.check_rust import replace_once, reviewed_source, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
KERNEL = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/"
BLOB = "32583cc7906d9acba8db65700d748d373631adf2"


def annotated(compiler, mutation=None):
    rev = (ROOT / "omega-revision").read_text().strip()
    path = KERNEL + "substitution.rs"

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    if (
        git("rev-parse", "HEAD") != rev
        or git("rev-parse", rev + ":" + path) != BLOB
        or git("hash-object", path) != BLOB
    ):
        raise ValueError(
            "Review the changed substitution worklist before verifying its projection"
        )
    source = (compiler / path).read_text(encoding="utf-8")
    if mutation is not None:
        source = replace_once(source, *mutation)
    body = unique_match(
        source, r"fn remap\(.*?\) -> Result<TermHandle, u32> \{(.*?)^\}"
    )
    work = unique_match(source, r"^(enum Work \{.*?^\})")
    capacity = unique_match(
        reviewed_source(compiler), r"const MAX_SUBTERMS: usize = (\d+);"
    )
    inserts = re.findall(r"mapped\.insert\([^;]+;", body)
    if len(inserts) != 3:
        raise ValueError(
            "Expected one memoization action for each way to finish a term"
        )
    guards = re.findall(r"if (operation\.preserves\(arena, [^)]*\))", body)
    if len(guards) != 2:
        raise ValueError("Expected the root and interior preservation checks")
    child_scope = unique_match(
        body, r"scope: operation\.(child_scope\(scope, (?:binders|0)\)),"
    )
    child_pop = unique_match(
        body,
        r'(children\[(?:index|0)\] = values\.pop\(\).expect\("one result per child slot"\);)',
    )
    changed = unique_match(body, r"\.any\(\|\(\(child, _\), new\)\| ([^)]*)\);")
    projection = {
        "MAX": capacity,
        "WORK": work,
        "INITIAL": unique_match(body, r"let mut pending = (.*?);"),
        "ROOT_GUARD": guards[0].replace("operation.preserves(arena, ", "preserves("),
        "TERM_GUARD": guards[1].replace("operation.preserves(arena, ", "preserves("),
        "CACHE_GET": unique_match(
            body, r"if let Some\(&result\) = (mapped\.get\(.*?\)) \{"
        ),
        "CACHE_SKIP": inserts[0],
        "CACHE_LEAF": inserts[1],
        "CACHE_FINISH": inserts[2],
        "FINISH": unique_match(body, r"pending\.push\((Work::Finish \{.*?\})\)"),
        "CHILD_SCOPE": child_scope,
        "POP_CHILD": child_pop.replace("[index]", "[n]"),
        "CHANGED": changed.replace("child", "slots[i].0").replace("new", "children[i]"),
    }
    template = (HERE / "worklist.rs.in").read_text(encoding="utf-8")
    for key, value in projection.items():
        template = replace_once(template, "@@" + key + "@@", value)
    return template


def check(verus, compiler, out):
    code = annotated(compiler)
    verify_case(verus, out, "remap", code)
    # The ranked forest is needed only for termination. Check the same result
    # contract independently for every returning call, including without it.
    partial = replace_once(
        code,
        "fn remap(root:",
        "#[verifier::exec_allows_no_decreases_clause]\nfn remap(root:",
    )
    partial = replace_once(
        partial, "obeys_key_model::<Key>(),ranked(cost)", "obeys_key_model::<Key>()"
    )
    partial = replace_once(partial, "decreases work_cost(pending@,cost),", "")
    verify_case(verus, out, "remap_on_success", partial)
    for name, old, new, diagnostic in [
        (
            "memoize_without_scope",
            "mapped.get(&(term, scope))",
            "mapped.get(&(term, 0))",
            "invariant not satisfied",
        ),
        (
            "discard_edge_binders",
            "scope: operation.child_scope(scope, binders)",
            "scope: operation.child_scope(scope, 0)",
            "invariant not satisfied",
        ),
        (
            "write_only_first_child",
            "children[index] = values.pop()",
            "children[0] = values.pop()",
            "invariant not satisfied",
        ),
        (
            "reuse_changed_term",
            "|((child, _), new)| child != new",
            "|((child, _), new)| false",
            "invariant not satisfied",
        ),
    ]:
        verify_case(verus, out, name, annotated(compiler, (old, new)), diagnostic)
