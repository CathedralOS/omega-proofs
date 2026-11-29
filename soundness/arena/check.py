"""Check live handle resolution and the two scope-summary queries."""

import re
from pathlib import Path
from soundness.arena.insert_source import parse

from soundness.batch.check import reviewed
from soundness.levels.check_rust import replace_once, reviewed_source, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def function(source, signature):
    return unique_match(source, signature + r" \{\n(.*?)\n\s{0,8}\}")


def annotated(compiler):
    storage = reviewed(compiler)["arena.rs"]
    terms = reviewed_source(compiler)

    def accessor(name, result):
        return function(storage, rf"pub const fn {name}\(self\) -> {result}")

    resolve = unique_match(
        storage,
        r"fn index_from_valid_handle\(&self, handle: Handle<T>\) -> usize \{(.*?)^    \}",
    )
    optional = re.compile(
        r"(self\s*\.slot_metadata\(\)\s*\.(?:generations|occupied)\s*\.get\(index\))\s*\.is_some_and\(\|(\w+)\| (\*\w+(?: == handle\.generation\(\))?)\)"
    )
    resolve, count = optional.subn(
        lambda m: (
            "(match " + m[1] + " {Some(" + m[2] + ") => " + m[3] + ",None => false})"
        ),
        resolve,
    )
    if count != 2:
        raise ValueError("Review the generation and occupation tests")

    def query(name, ty):
        body = unique_match(
            terms,
            rf"fn {name}\(&self, term: TermHandle\) -> Option<{ty}> \{{(.*?)^    \}}",
        )
        # A borrowed option of a Copy tuple can be read by value.
        row = unique_match(
            body,
            r"(self\s*\.binding_requirements\s*\.get\(term.arena_index\(\) as usize\))\s*\.copied\(\)\s*\.flatten\(\)\?;",
        )
        chain = unique_match(
            body, r"(self\s*\.binding_requirements\s*\.get\([^;]+?\.flatten\(\)\?)"
        )
        body = replace_once(body, chain, "(*(" + row + "?))?")
        guard, payload = re.search(
            r"\((generation == term\.generation\(\))\)\.then_some\((\w+)\)", body
        ).groups()
        body = replace_once(
            body,
            "(" + guard + ").then_some(" + payload + ")",
            "if " + guard + " {Some(" + payload + ")} else {None}",
        )
        return body

    storage_index = function(
        storage, r"fn storage_index_from_arena_index\(arena_index: u32\) -> usize"
    )
    if (
        " ".join(storage_index.split())
        != "arena_index .checked_sub(1) .and_then(|index| usize::try_from(index).ok()) .unwrap_or_else(invalid_index)"
    ):
        raise ValueError("Review the one-based arena slot conversion")
    get = function(storage, r"pub fn try_get\(&self, handle: Handle<T>\) -> Option<&T>")
    get = replace_once(
        get,
        "self.items.get(self.index_from_valid_handle(handle))",
        """let i=self.index_from_valid_handle(handle);
        let _length=self.items.len();
        assert(i < self.items.len() <==> self.live(handle));
        self.items.get(i)""",
    )
    values = {
        "INDEX": accessor("arena_index", "u32"),
        "GEN": accessor("generation", "u32"),
        "VALID": accessor("is_valid", "bool"),
        "INVALID": function(storage, r"fn invalid_index\(\) -> usize"),
        "STORAGE": "match id.checked_sub(1) {Some(i)=>i as usize,None=>invalid_index()}",
        "RESOLVE": resolve,
        "GET": get,
        "REQUIRED": query("required_bindings", "u32"),
        "PARAMS": query("has_level_params", "bool"),
    }
    template = (HERE / "lookup.rs.in").read_text(encoding="utf-8")
    for key, code in values.items():
        template = replace_once(template, "@@" + key + "@@", code)
    return template


def check(verus, compiler, out):
    code = annotated(compiler)
    verify_case(verus, out, "resolve", code)
    for name, old, new in [
        (
            "accept_stale_generation",
            "handle.generation() == self.fresh_generation",
            "true",
        ),
        (
            "ignore_released_slot",
            "Some(occupied) => *occupied",
            "Some(occupied) => true",
        ),
        ("use_storage_zero", "match id.checked_sub(1)", "match id.checked_sub(0)"),
        (
            "use_stale_summary",
            "if generation == term.generation() {Some(required)",
            "if true {Some(required)",
        ),
    ]:
        verify_case(
            verus,
            out,
            name,
            replace_once(code, old, new),
            "postcondition not satisfied",
        )


def insertion_code(compiler):
    code = annotated(compiler)
    storage = reviewed(compiler)["arena.rs"]
    body = unique_match(
        storage,
        r"pub fn insert\(&mut self, item: T\) -> Handle<T> \{\s*(self.bump_revision\(\);.*?)^    \}",
    )
    # The metadata adapter views a missing option as empty metadata. Its
    # materialization for writing has the same free-list and slot-table view.
    pop = unique_match(
        body,
        r"(self\s*\.slot_metadata\s*\.as_mut\(\)\s*\.and_then\(\|metadata\| metadata\.free_indices\.pop\(\)\))",
    )
    body = replace_once(body, pop, "self.metadata.free_indices.pop()")
    body = replace_once(body, "self.bump_revision();", "")
    body = replace_once(
        body, "self.slot_metadata_mut().occupied", "self.metadata.occupied"
    )
    body = replace_once(
        body,
        "let index = storage_index_from_arena_index(arena_index);",
        """assert(free.contains(arena_index));
            assert(self.metadata.free_indices@==free.drop_last());
            assert(!self.metadata.free_indices@.contains(arena_index));
            let index = storage_index_from_arena_index(arena_index);""",
    )
    body = replace_once(
        body,
        "return Handle::from_parts",
        """proof {
            assert forall|h:Handle| #[trigger] before.live(h) implies self.live(h) &&
                self.items@[h.arena_index-1]==before.items@[h.arena_index-1] by {
                assert(h.arena_index!=arena_index);
            }
            assert forall|k:u32| #[trigger] self.metadata.free_indices@.contains(k) implies
                0<k<=self.items.len() && !self.metadata.occupied@[k-1] && self.metadata.generations@[k-1]>0 by {
                assert(free.contains(k));
            }
        }
        return Handle::from_parts""",
    )
    append = unique_match(
        storage, r"fn append_slot_metadata\(&mut self\) \{(.*?)^    \}"
    )
    append = replace_once(append, "self.slot_metadata_mut()", "&mut self.metadata")
    handle = unique_match(
        storage,
        r"pub const fn from_parts\(arena_index: u32, generation: u32\) -> Self \{(.*?)^    \}",
    )
    handle = replace_once(handle, "marker: PhantomData,", "")
    next_index = function(storage, r"fn next_arena_index\(storage_len: usize\) -> u32")
    if (
        " ".join(next_index.split())
        != 'storage_len .checked_add(1) .and_then(|index| index.try_into().ok()) .expect("arena index overflow")'
    ):
        raise ValueError("Review the checked conversion for new arena slots")
    template = (HERE / "insert.rs.in").read_text(encoding="utf-8")
    for key, text in [
        ("HANDLE", handle),
        ("NEXT", 'len.checked_add(1).expect("arena index overflow") as u32'),
        ("APPEND_METADATA", append),
        ("INSERT", body),
    ]:
        template = replace_once(template, "@@" + key + "@@", text)
    return code + "\n" + template


def check_insert(verus, compiler, out):
    code = insertion_code(compiler)
    verify_case(verus, out, "insert", code)
    for name, old, new, diagnostic in [
        (
            "overwrite_first_item",
            "self.items[index] = item",
            "self.items[0] = item",
            "assertion failed",
        ),
        (
            "reuse_wrong_generation",
            "Handle::from_parts(arena_index, self.slot_metadata().generations[index])",
            "Handle::from_parts(arena_index, self.fresh_generation)",
            "postcondition not satisfied",
        ),
        (
            "append_vacant_slot",
            "metadata.occupied.push(true)",
            "metadata.occupied.push(false)",
            "postcondition not satisfied",
        ),
    ]:
        verify_case(verus, out, name, replace_once(code, old, new), diagnostic)


def store_code(compiler):
    code = insertion_code(compiler)
    terms = reviewed_source(compiler)
    store = parse(terms).store
    store = replace_once(
        store,
        "        handle",
        """        proof {
            assert forall|old_h:Handle| #[trigger] before.terms.live(old_h) implies self.entry(old_h)==before.entry(old_h) by {
                assert(handle.arena_index!=old_h.arena_index);
            }
            assert forall|q:Handle| q!=handle implies #[trigger] self.entry(q)==before.entry(q) by {
                if !before.terms.live(q) {assert(!self.terms.live(q));}
            }
        }
        handle""",
    )
    template = (HERE / "store.rs.in").read_text(encoding="utf-8")
    return code + "\n" + replace_once(template, "@@STORE@@", store)


def check_bound(verus, compiler, out):
    terms = reviewed_source(compiler)
    variable = unique_match(
        terms, r"Term::Variable\(index\) => (index\.checked_add\(1\)),"
    )
    step = unique_match(
        terms,
        r"try_fold\(0u32, \|required, \(child, binders\)\| \{\s*Some\((required\.max\(self\.required_bindings\(child\)\?\.saturating_sub\(binders\)\))\)",
    )
    step = replace_once(step, "self.required_bindings(child)?", "child_bound")
    template = (HERE / "bound.rs.in").read_text(encoding="utf-8")
    template = replace_once(template, "@@VAR@@", variable)
    template = replace_once(template, "@@UPDATE@@", "required = " + step + ";")
    code = store_code(compiler) + "\n" + template
    verify_case(verus, out, "bound_preservation", code)
    verify_case(
        verus,
        out,
        "ignore_previous_children",
        replace_once(
            code,
            "required.max(child_bound.saturating_sub(binders))",
            "child_bound.saturating_sub(binders)",
        ),
        "assertion failed",
    )


def check_store(verus, compiler, out):
    code = store_code(compiler)
    verify_case(verus, out, "store", code)
    for name, old, new in [
        (
            "drop_variable_bound",
            "Some((handle.generation(), required, has_level_params))",
            "Some((handle.generation(), 0, has_level_params))",
        ),
        (
            "clear_universe_flag",
            "Some((handle.generation(), required, has_level_params))",
            "Some((handle.generation(), required, false))",
        ),
    ]:
        verify_case(
            verus,
            out,
            name,
            replace_once(code, old, new),
            "postcondition not satisfied",
        )
