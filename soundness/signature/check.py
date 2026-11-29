from pathlib import Path

from soundness.batch.check import reviewed
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def annotated(raw):
    body = unique_match(raw, r"fn check_from\(.*?\) -> Result<Signature, SignatureCheckError> \{(.*?)^\}")
    kind = unique_match(raw, r"(pub enum DeclarationKind \{.*?^\})").replace("    #[default]\n", "")
    decl = unique_match(raw, r"(pub struct Declaration \{.*?^\})")
    # Both inner ? operations leave the local closure. Its sole consumer
    # attaches the current position and immediately propagates the error.
    closure = unique_match(body, r"(let formed = \{.*?^                \}\)\?;)")
    context = unique_match(closure, r"(let context = .*?;)")
    sort = unique_match(closure, r"(infer_sort\(.*?\))\?;")
    typing = unique_match(closure, r"(check_type\(.*?\))\?;")
    supported = ("let formed = { CONTEXT (|| { SORT?; if let Some(body) = declaration.body "
                 "{ TYPING?; } Ok::<_, CoreError>(()) })() }; formed.map_err(|error| SignatureCheckError "
                 "{ declaration: position, error, })?;")
    if " ".join(closure.replace(context, "CONTEXT").replace(sort, "SORT").replace(typing, "TYPING").split()) != supported:
        raise ValueError("Review the local signature-error continuation")
    failure = "{ return Err(SignatureCheckError{declaration: position,error}); }"
    body = replace_once(body, closure, context + "\n" + "if let Err(error) = " + sort + failure +
        "\nif let Some(body) = declaration.body { if let Err(error) = " + typing + failure + " }")
    body = replace_once(body, "while position < declarations.len() {", """let ghost mut widths =
        choose|w:Seq<nat>| forms(signature.entries@,w);
    while position < declarations.len()
        invariant position <= declarations.len(), signature.entries@ == declarations@.take(position as int),
            forms(signature.entries@,widths),
        decreases declarations.len() - position,
    {
        let ghost prefix = signature.entries@;""")
    body = replace_once(body, "signature.push(declaration.clone());", """proof {
            let one = seq![*declaration];
            assert(legal_step(prefix,one));
            append(prefix,widths,one);
            assert(prefix+one =~= declarations@.take(position+1));
            assert(prefix+one =~= prefix.push(*declaration));
            widths = widths.push(1);
        }
        signature.push(*declaration);""")
    body = replace_once(body, "position += consumed;", """proof {
            let block = declarations@.subrange(position as int,position+consumed);
            assert(block[0] == *declaration);
            append(prefix,widths,block);
            assert(prefix+block =~= declarations@.take(position+consumed));
            widths = widths.push(consumed as nat);
        }
        position += consumed;""")
    body = replace_once(body, "Ok(signature)", """proof {
        assert(declarations@.take(position as int) =~= declarations@);
        assert(exists|w:Seq<nat>| forms(signature.entries@,w));
    }
    Ok(signature)""")
    template = (HERE / "formation.rs.in").read_text(encoding="utf-8")
    start = unique_match(raw, r"pub fn check_signature_with_attribution\(.*?\) -> Result<Signature, SignatureCheckError> \{\s*(check_from\(.*?\))\s*\}")
    start = replace_once(start, "Signature::new()", "signature")
    public = unique_match(raw, r"pub fn check_signature\(.*?\) -> Result<Signature, CoreError> \{\s*(check_signature_with_attribution\(.*?\))\.map_err\(\|failure\| failure.error\)\s*\}")
    for key, text in [("BODY",body), ("KIND",kind), ("DECL",decl), ("START",start), ("PUBLIC",public)]:
        template = replace_once(template, "@@" + key + "@@", text)
    return template


def check(verus, out):
    sources = reviewed()
    raw = sources["signature.rs"]
    code = annotated(raw)
    verify_case(verus, out, "signature_prefix", code)
    controls = [
        ("wrong_declared_type", "body, declaration.ty, budget)", "body, body, budget)", "assertion failed"),
        ("assume_definition", "if let Some(body) = declaration.body", "if let Some(body) = None::<u64>", "assertion failed"),
        ("wrong_universe_arity", "with_level_arity(declaration.level_arity)", "with_level_arity(0)", "assertion failed"),
        ("discard_prior_declarations", ".with_signature(signature.clone());", ".with_signature(Signature::new());", "assertion failed"),
        ("skip_mutual_head", "num_mutual == 0 || mutual_index != 0", "num_mutual == 0", "precondition not satisfied"),
    ]
    for name, old, new, diagnostic in controls:
        verify_case(verus, out, name, replace_once(code, old, new), diagnostic)
