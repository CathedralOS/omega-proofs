"""Project the derived Term clone and the kernel's iterative universe clone."""

from pathlib import Path
import re

from soundness.level_substitution.check import annotated as level_traversal
from soundness.levels.check_rust import replace_once, unique_match

HERE = Path(__file__).resolve().parent


def clone_program(compiler, expanded, arena, library):
    if not re.search(r"impl<T> Clone for Handle<T> \{\s*#\[inline\]\s*fn clone\(&self\) -> Self \{\s*\*self\s*\}", arena):
        raise ValueError("Review handle cloning before copying term children")

    # On a successful Vec<Level> clone, the standard library initializes every
    # slot by cloning the element at the same index. Level has a custom Clone.
    alloc = library / "alloc/src"
    vector = (alloc / "vec/mod.rs").read_text(encoding="utf8")
    slice_code = (alloc / "slice.rs").read_text(encoding="utf8")
    for src, fragment in (
        (vector, "<[T]>::to_vec_in(self, alloc)"),
        (slice_code, "return T::to_vec(self, alloc);"),
        (slice_code, "let mut vec = Vec::with_capacity_in(s.len(), alloc);"),
        (slice_code, "for (i, b) in s.iter().enumerate().take(slots.len()) { guard.num_init = i; slots[i].write(b.clone()); }"),
        (slice_code, "vec.set_len(s.len());"),
    ):
        if fragment not in " ".join(src.split()):
            raise ValueError("Review the standard library's cloned slice layout")

    if not re.search(r"impl<T> Clone for Handle<T> \{\s*#\[inline\]\s*fn clone\(&self\) -> Self \{\s*\*self\s*\}\s*\}", arena):
        raise ValueError("Review cloning a physical handle and its generation")

    level = level_traversal(compiler)
    level = level[:level.index("spec fn argument(")]
    level = replace_once(level, unique_match(level, r"(pub enum Level \{.*?^\})"), "use super::Level;")
    level = "mod cloned_universes {\n" + level + "\n}\n}\n"

    def derived(kind):
        return unique_match(expanded, rf"impl ::core::clone::Clone for {kind} \{{\s*#\[inline\]\s*fn clone\(&self\) -> Self \{{(.*?)^        \}}").replace("Self::", kind + "::")

    call = "::core::clone::Clone::clone"
    sort = derived("Sort").replace(call + "(__self_0)", "__self_0.clone()")
    term = derived("Term")
    term = replace_once(term, "Term::Sort(" + call + "(__self_0))", "Term::Sort(copy_sort(__self_0))")
    term = replace_once(term, "levels: " + call + "(__self_1)", "levels: copy_levels(__self_1)")
    term = re.sub(r"::core::clone::Clone::clone\((__self_\d+)\)", r"*\1", term)
    template = (HERE / "row_clone.rs.in").read_text(encoding="utf8")
    return level + replace_once(replace_once(template, "@@SORT@@", sort.replace("match self", "match row")),
                                "@@TERM@@", term.replace("match self", "match row"))
