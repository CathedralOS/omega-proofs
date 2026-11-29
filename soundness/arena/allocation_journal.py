"""Transfer a checked insertion journal across a physical TermArena clone."""

from pathlib import Path
import re
import subprocess

from soundness.arena.allocation import model as allocation_model
from soundness.batch.check import reviewed
from soundness.ground.driver import matching
from soundness.importing.row_clone import clone_program
from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once
from soundness.reduction.check_rebuild import expanded_kernel
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def clone_fields(expanded, storage):
    def tokens(s):
        return re.findall(r"\w+|[^\w\s]", s)

    def body(src, owner):
        start = src.index("fn clone(&self)", src.index(owner))
        left = src.index("{", start)
        return src[left + 1:matching(src, left) - 1].strip()

    def exact(actual, expected, who):
        if tokens(actual) != tokens(expected):
            raise ValueError(f"Review {who} clone field transfer: {actual}")

    exact(body(expanded, "impl ::core::clone::Clone for TermArena"),
          "TermArena { terms: ::core::clone::Clone::clone(&self.terms), "
          "binding_requirements: ::core::clone::Clone::clone(&self.binding_requirements), }", "TermArena")
    meta = body(storage, "impl Clone for SlotMetadata")
    exact(meta, """Self {generations:self.generations.clone(),occupied:self.occupied.clone(),
                       free_indices:self.free_indices.clone(),}""", "SlotMetadata")
    fields = body(storage, "impl<T: Clone> Clone for Arena<T>")
    exact(fields, """Self {dummy:self.dummy.clone(),items:self.items.clone(),
          slot_metadata: if self.implicit_slot_metadata { None } else { self.slot_metadata.clone() },
          active_count:self.active_count,fresh_generation:self.fresh_generation,fresh:self.fresh,
          implicit_slot_metadata:self.implicit_slot_metadata,revision:self.revision.copy(),
          rewrite_revision:self.rewrite_revision,}""", "Arena")
    # The projected store has no dummy or revision counter. It uses an empty
    # Metadata in place of the absent metadata pointer on the implicit path.
    fields = fields.replace("dummy: self.dummy.clone(),", "").replace("revision: self.revision.copy(),", "")
    fields = fields.replace("self.items.clone()", "copy_items(&self.items)")
    fields = fields.replace("slot_metadata: if", "metadata: if").replace("None",
                  "Metadata{generations:Vec::new(),occupied:Vec::new(),free_indices:Vec::new()}")
    return meta, fields.replace("self.slot_metadata.clone()", "self.metadata.copy_fields()")


def check_bulk_copy(source):
    start = source.index("impl<T: TrivialClone> ConvertVec for T")
    opening = source.index("{", start)
    body = re.sub(r"//[^\n]*", "", source[opening:matching(source, opening)])
    expected = """{ #[inline] fn to_vec<A: Allocator>(s: &[Self], alloc: A) -> Vec<Self, A> {
        let len = s.len();
        let mut v = Vec::with_capacity_in(len, alloc);
        if len > 0 { unsafe { s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len); v.set_len(len); } }
        v
    } }"""
    if re.findall(r"\w+|[^\w\s]", body) != re.findall(r"\w+|[^\w\s]", expected):
        raise ValueError("Review the standard library's bulk metadata clone")


def model(compiler):
    code = allocation_model(compiler)
    # Publish the returned slot/generation and size bounds from the same three
    # Rust calls. This lets a cloned checkpoint resume on a reused slot.
    for old, new in (
        ("ensures final(self).live(r),final(self).items@",
         "ensures r==next_key(old(self)),final(self).live(r),final(self).items@"),
        ("ensures !old(self).terms.live(h),final(self).terms.live(h),",
         "ensures h==next_key(&old(self).terms),!old(self).terms.live(h),final(self).terms.live(h),"),
        ("ensures final(self).terms.valid_metadata(),\n            forall|q:Handle| q.arena_index",
         "ensures h==next_key(&old(self).terms),final(self).terms.grew_by_at_most_one(&old(self).terms),"
         "final(self).terms.valid_metadata(),\n            forall|q:Handle| q.arena_index"),
    ):
        code = replace_once(code, old, new)
    expanded = expanded_kernel(compiler)
    storage = reviewed(compiler)["arena.rs"]
    sysroot = subprocess.check_output(["rustc", "+" + RUST, "--print", "sysroot"], text=True).strip()
    library = Path(sysroot) / "lib/rustlib/src/rust/library"
    slices = (library / "alloc/src/slice.rs").read_text(encoding="utf8")
    check_bulk_copy(slices)
    clone = clone_program(compiler, expanded, storage, library)
    meta, fields = clone_fields(expanded, storage)
    fragment = (HERE / "allocation_journal.rs.in").read_text(encoding="utf8")
    return code + clone + replace_once(replace_once(fragment, "@@META@@", meta), "@@FIELDS@@", fields)


def check(verus, compiler, out):
    code = model(compiler)
    verify_case(verus, out, "allocation_journal", code)
    mutants = (
        ("copy_stale_pi_child", "codomain: *__self_1,",
         "codomain: Handle{arena_index:__self_1.arena_index,generation:0},",
         "clone_for_entry", "postcondition not satisfied"),
        ("copy_without_summaries", "binding_requirements:copy_summaries(&self.binding_requirements)",
         "binding_requirements:Vec::new()", "TermArena::copy_for_journal", "assertion failed"),
        ("skip_first_input", "let item=clone_for_entry(&rows[i]);",
         "let item=clone_for_entry(&rows[0]);", "record_rows", "assertion failed"),
        ("stale_slot_matches_suffix", "ws[hi-1].key==h",
         "ws[hi-1].key.arena_index==h.arena_index", "transfer_cut", "postcondition not satisfied"),
    )
    for name, old, new, function, failure in mutants:
        if function == "clone_for_entry":
            old = "Term::Pi {\n                        domain: *__self_0,\n                        " + old
            new = old.replace("codomain: *__self_1,", new)
        verify_case(verus, out, name, replace_once(code, old, new), failure, function=function)
