"""Use signature formation on semantic rows in the composed receiver proof."""

import re
from pathlib import Path

from soundness.levels.check_rust import replace_once
from soundness.signature.check import annotated

HERE = Path(__file__).resolve().parent


def compose(raw, entry):
    src = annotated(raw)
    src = src[src.index("struct Signature {") :]
    src = src.replace("struct TermArena;\n", "").replace("struct Budget;\n", "")
    # Only the initial arena interpretation is stored in this projection.
    # Forming a native block may extend the candidate signature.
    src = src.replace("&mut TermArena", "&TermArena")
    src = (
        src.replace("ty:u64", "ty:H")
        .replace("t:u64", "t:H")
        .replace("term:u64", "term:H")
    )
    names = {
        "Signature": "FormationSignature",
        "Context": "FormationContext",
        "CoreError": "FormationError",
        "infer_sort": "formation_infer_sort",
        "check_type": "formation_check_type",
        "check_signature": "formation_check_signature",
    }
    src = re.sub(r"\b(" + "|".join(names) + r")\b", lambda m: names[m[1]], src)
    start = src.index("uninterp spec fn has_sort")
    end = src.index("spec fn legal_step", start)
    src = (
        src[:start]
        + """spec fn has_sort(ds:Seq<Declaration>,a:u32,h:H)->bool {
        is_type(signature_meanings(ds),a,seq![],dest(h))
    }
    spec fn has_type(ds:Seq<Declaration>,a:u32,t:H,ty:H)->bool {
        derives(signature_meanings(ds),a,seq![],dest(t),dest(ty))
    }
    spec fn native_formation(ds:Seq<Declaration>,block:Seq<Declaration>,m:u32,p:u32,k:u32)->bool {
        native_block(signature_meanings(ds),signature_meanings(block),m,p,k)
    }
    """
        + src[end:]
    )
    # Replace the previous external assumption with the checked function
    # and make the exported premise a derivation on the semantic signature.
    start = entry.index("#[verifier::external_body]\nfn check_signature(")
    end = entry.index("impl Context {", start)
    entry = entry[:start] + entry[end:]
    entry = replace_once(
        entry,
        "let signature = check_signature(arena,",
        "let signature = checked_signature(arena,",
    )
    entry = replace_once(
        entry,
        "uninterp spec fn formed_signature(sig: Seq<DeclView>) -> bool;",
        "spec fn formed_signature(sig: Seq<DeclView>) -> bool {exists|w:Seq<nat>| semantic_forms(sig,w)}",
    )
    return (
        entry
        + "\nverus! {\n"
        + src
        + "\n"
        + (HERE / "formation.rs.in").read_text(encoding="utf-8")
    )
