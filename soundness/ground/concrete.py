"""Connect the atom-specialized Rust loop to the receiver's concrete witness and goal."""

from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.driver import atomic_rules, generate

HERE = Path(__file__).resolve().parent


def empty_signature(module, source):
    """Specialize check_from at the empty prefix used by the public entry."""
    one(
        source,
        r"check_signature_with_attribution\(arena, declarations, budget\)\.map_err\(\|failure\| failure.error\)",
    )
    one(source, r"check_from\(arena, Signature::new\(\), declarations, 0, budget\)")
    one(source, r"pub fn new\(\) -> Self \{\s*Self::default\(\)\s*\}")
    body = one(
        source, r"fn check_from\(.*?Result<Signature, SignatureCheckError> \{(.*?)^\}"
    )
    guard = one(body, r"^    (while position < declarations.len\(\)) \{")
    returned = one(body, r"^    (Ok\(signature\))\s*$")
    predicate = "uninterp spec fn formed_signature(sig:Seq<DeclView>)->bool;"
    module = change(
        module,
        predicate,
        """uninterp spec fn formed_nonempty_signature(sig:Seq<DeclView>)->bool;
spec fn formed_signature(sig:Seq<DeclView>)->bool {sig.len()==0 || formed_nonempty_signature(sig)}""",
    )
    marker = "#[verifier::external_body]\nfn check_signature("
    start = module.index(marker)
    end = module.index("{unimplemented!()}", start)
    contract = module[start:end]
    nonempty = change(contract, "fn check_signature(", "fn check_nonempty_signature(")
    nonempty = change(
        nonempty, "requires allocation_ready", "requires sig.len()>0,allocation_ready"
    )
    checked = (
        contract.removeprefix("#[verifier::external_body]\n")
        + """{
        if sig.len()>0 {return check_nonempty_signature(arena,sig,_budget);}
        let position=0usize;
        let declarations=sig;
        let signature=Signature{declarations:Ghost(Seq::empty())};
        """
        + guard
        + """ invariant declarations.len()==0, decreases 0int, {unreachable!();}
        assert(signatures(&arena.terms,sig@) =~= seq![]);
        """
        + returned
        + "\n    }"
    )
    return change(
        module,
        contract + "{unimplemented!()}",
        nonempty + "{unimplemented!()}\n" + checked,
    )


def specialize(module, raw, signature):
    module = empty_signature(module, signature)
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
    return module + "\n" + wrapper + "\nmod atomic_driver {\n" + driver + "\n}\n"
