"""Connect the atom-specialized Rust loop to the receiver's concrete witness and goal."""

from pathlib import Path

from soundness.application.check import change
from soundness.ground.declarations import attach as attach_declarations
from soundness.ground.driver import atomic_rules, generate

HERE = Path(__file__).resolve().parent


def specialize(module, raw, compiler):
    start = module.index("#[verifier::external_body]\nfn drive_in_context(")
    end = module.index("{unimplemented!()}", start)
    contract = module[start:end]
    other = change(contract, "fn drive_in_context", "fn drive_other")
    other = change(
        other,
        "requires allocation_ready",
        """requires
        (c.bindings.len()==0 && op is Check) ==> (
            atom_of(tree_at(&old(arena).terms,op->Check_term)).is_none() ||
            atom_of(tree_at(&old(arena).terms,op->Check_expected)).is_none()),
        allocation_ready""",
    )
    wrapper = (HERE / "concrete.rs.in").read_text(encoding="utf-8")
    rules = atomic_rules()
    wrapper = change(wrapper, "@@ATOM_RULES@@", rules)
    wrapper = change(wrapper, "@@REST@@", other + "{unimplemented!()}")
    wrapper = change(
        wrapper,
        "@@DRIVER@@",
        contract.removeprefix("#[verifier::external_body]\n").replace(
            "_budget:", "budget:"
        ),
    )
    module = change(module, contract + "{unimplemented!()}", "")
    module = change(
        module,
        "uninterp spec fn derives(sig:Seq<DeclView>,arity:u32,ctx:Seq<Option<Tree>>,t:Option<Tree>,ty:Option<Tree>)->bool;",
        "",
    )
    storage = (HERE / "driver_store.rs.in").read_text(encoding="utf-8")
    driver = change(generate(raw, storage), rules, "use super::{Atom,proves_atom};")
    program = module + "\n" + wrapper + "\nmod atomic_driver {\n" + driver + "\n}\n"
    return attach_declarations(program, compiler)
