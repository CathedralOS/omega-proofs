from pathlib import Path

from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
TYPING = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/typing.rs"


def check(verus, compiler, out):
    source = (compiler / TYPING).read_text(encoding="utf-8")
    position = unique_match(source, r"^fn binding_position\(depth: usize, index: u32\) -> Option<\(usize, u32\)> (\{.*?^\})")
    lookup = unique_match(source, r"^    pub fn lookup\(&self, arena: &mut TermArena, index: u32\) -> Option<TermHandle> (\{.*?^    \})")
    template = (HERE / "lookup.rs.in").read_text(encoding="utf-8")
    code = replace_once(replace_once(template, "@@POSITION@@", position), "@@LOOKUP@@", lookup)
    verify_case(verus, out, "context_lookup", code)
    # The previous implementation checked the vector position at pointer width.
    # Verus must still reject the subsequent u32 lift on a wider host.
    previous = """{
        let position = self
            .bindings
            .len()
            .checked_sub(usize::try_from(index).ok()?.checked_add(1)?)?;
        let stored = self.bindings[position];
        Some(shift(arena, stored, 0, index + 1))
    }"""
    verify_case(verus, out, "previous_lookup", replace_once(code, lookup, previous),
                "possible arithmetic underflow/overflow")
    verify_case(verus, out, "wrong_slot", replace_once(code, "self.bindings[position]", "self.bindings[0]"),
                "postcondition not satisfied")
    verify_case(verus, out, "wrong_shift", replace_once(code, "shift(arena, stored, 0, distance)",
                                                       "shift(arena, stored, 0, index)"),
                "postcondition not satisfied")
