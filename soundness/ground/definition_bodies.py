"""Use the checked declaration prefix when a definition body is a direct name."""

from pathlib import Path

from soundness.application.check import change
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).parent


def template(name):
    return (HERE / name).read_text(encoding="utf8")


def attach(code):
    # The generic fallback, formation, and witness driver must all select
    # the same enlarged fragment. Keep the old name for its literal subset.
    code = code.replace("atomic_signature(", "ordinary_value_signature(")
    code = change(
        code,
        "(match d.body {None=>true,Some(tree)=>atom_of(tree).is_some()})",
        "(match d.body {None=>true,Some(tree)=>atom_of(tree).is_some() || name_of(tree).is_some()})",
    )
    code = change(
        code,
        "Some(t)=>proves_atom(atom_of(t).unwrap(),atom_of(d.ty).unwrap()) &&",
        """Some(t)=>(match atom_of(t) {
            Some(v)=>proves_atom(v,atom_of(d.ty).unwrap()),None=>named_derivation(prefix,t,d.ty),
        }) &&""",
    )
    code = change(
        code,
        "if observe(a,h).is_none() {return false;}",
        "if observe(a,h).is_none() && observe_name(a,h).is_none() {return false;}",
    )
    code = change(
        code,
        "fn check_atomic_row(arena:",
        template("definition_prefix.rs.in") + "\nfn check_atomic_row(arena:",
    )
    code = change(
        code,
        "Ghost(prefix):Ghost<Seq<DeclView>>)->(result:Result<(),()>)",
        "rows:&[Declaration],Ghost(prefix):Ghost<Seq<DeclView>>)->(result:Result<(),()>)",
    )
    code = change(
        code,
        "context.sig@==prefix, context.bindings.len()==0,",
        "context.sig@==prefix, context.bindings.len()==0,\n        ordinary_value_signature(prefix),prefix==signatures(&old(arena).terms,rows@),",
    )
    code = change(
        code,
        """        let body=observe(arena,h).unwrap();
        let ghost before=arena.terms;
        let verdict=atomic_driver::certificate_check(arena,Ghost(before),h,body,d.ty,declared);""",
        """        let ghost before=arena.terms;
        proof {keep_selected_prefix(&origin,&before,rows@);}
        let verdict=if let Some(body)=observe(arena,h) {
            atomic_driver::certificate_check(arena,Ghost(before),h,body,d.ty,declared)
        } else {
            let index=observe_name(arena,h).unwrap();
            named_driver::check(arena,rows,h,index,d.ty,declared)
        };""",
    )
    code = change(
        code,
        "        let verdict=check_atomic_row(arena,d,&context,budget,Ghost(all.take(i)));",
        """        let (previous,_) = sig.as_slice().split_at(position);
        proof {
            selected_prefix(&origin,sig@,i);
            keep_selected_prefix(&origin,&before,previous@);
        }
        let verdict=check_atomic_row(arena,d,&context,budget,previous,Ghost(all.take(i)));""",
    )
    if "fn verify_empty_request(" in code:
        code = change(
            code,
            "ordinary_value_signature(judgment(chosen.arena,chosen.certificate).signature),\n        literal_bodies(judgment(chosen.arena,chosen.certificate).signature),",
            "atomic_signature(judgment(chosen.arena,chosen.certificate).signature),",
        )
        code = change(
            code,
            "pub(super) proof fn direct_opaque_name(",
            template("definition_path.rs.in")
            + "\npub(super) proof fn direct_opaque_name(",
        )
        code += "\nverus! {\n" + template("definition_empty.rs.in") + "\n}\n"
    return code


def check_controls(verus, compiler, code, out):
    cases = [
        (
            "skip_named_body_check",
            "named_driver::check(arena,rows,h,index,d.ty,declared)",
            "Ok(())",
            "result.is_ok() ==> atomic_row_formed",
            "check_atomic_row",
            None,
        ),
        (
            "use_future_declarations",
            "let (previous,_) = sig.as_slice().split_at(position);",
            "let previous=sig.as_slice();",
            "check_atomic_row(arena,d,&context,budget,previous",
            "check_signature",
            None,
        ),
    ]
    if "pub(super) proof fn empty_source" in code:
        cases.append(
            (
                "use_definition_as_its_own_source",
                "    follow_empty_definition(j,i,p)\n}",
                "    i\n}",
                "body.is_none()",
                "empty_source",
                "grant_walk",
            )
        )
    for name, before, after, message, fn, module in cases:
        verify_case(
            verus,
            out,
            name,
            change(code, before, after),
            message,
            function=fn,
            module=module,
        )
    observed = run_example(compiler, out, "defined_empty")
    (out / "compiled.log").write_text(observed, encoding="utf8")
    if (
        "Named definition bodies: direct and 12-step Empty witnesses, exact missing grant and forward refusal matched."
        not in observed.splitlines()
    ):
        raise ValueError(observed)
