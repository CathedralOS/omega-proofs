"""Compute both insert-time summaries from the concrete row and its live children."""

from pathlib import Path
from soundness.arena.check_arity import arity_function
from soundness.arena.insert_source import parse
from soundness.levels.check_rust import reviewed_source, replace_once, unique_match

HERE = Path(__file__).resolve().parent


def fragment(compiler):
    insertion = parse(reviewed_source(compiler))
    scope = (HERE.parent / "binders/level_scope.rs.in").read_text(encoding="utf8")
    scope = scope[
        scope.index("pub open spec fn scoped") : scope.index("fn check_level(")
    ]
    scope = scope.replace("#[verifier::loop_isolation(false)]", "").replace(
        "pub open spec fn scoped", "spec fn scoped"
    )
    var = unique_match(insertion.bound, r"Term::Variable\(index\) => (index\.checked_add\(1\)),")
    bound = unique_match(
        insertion.bound,
        r"try_fold\(0u32, \|required, \(child, binders\)\| \{\s*Some\((.*?)\)\s*\}\)",
    )
    params = unique_match(
        insertion.flags, r"try_fold\(false, \|has, \(child, _\)\| \{\s*Some\((.*?)\)\s*\}\)"
    )
    flags = unique_match(
        insertion.flags,
        r"Some\(levels\.iter\(\)\.any\(\|level\| (level\.parameter_arity\(\) > 0)\)\)",
    )
    unique_match(
        insertion.flags,
        r"Term::Sort\(sort\) => Some\(sort\.level\(\)\.parameter_arity\(\) > 0\)",
    )
    code = (HERE / "row_summaries.rs.in").read_text(encoding="utf8")
    for key, text in (
        ("SCOPE", scope),
        ("VAR", var),
        ("BOUND", bound),
        ("PARAMS", params),
        ("FLAG", flags.replace("parameter_arity()", "parameter_arity(Ghost(0))")),
    ):
        code = replace_once(code, "@@" + key + "@@", text)
    return arity_function(compiler) + "\n" + code
