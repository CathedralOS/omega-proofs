"""Attach inverse contracts and erased invariants to the physical row decoder."""

import argparse
import subprocess
from pathlib import Path

from soundness.key.check import row_table
from soundness.levels.check_rust import VERUS, replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def method(code, name, next_name, change):
    start = code.index("    fn " + name + "(")
    end = code.index("    fn " + next_name + "(", start + 1)
    return code[:start] + change(code[start:end]) + code[end:]


def post(code, clause):
    return code.replace("ensures", "ensures " + clause + ",", 1)


def level(code):
    # The ghost stack holds the right sibling that the real MaximumLeft
    # frame still has to read. All other pending frames consume no bytes.
    code = post(
        code, "level_possible(old(self).bytes@,old(self).pos as int) ==> r.is_ok()"
    )
    code = replace_once(
        code,
        "let mut frames = Vec::new();",
        """let mut frames = Vec::new();
        let ghost b=self.bytes@;
        let ghost enabled=level_possible(b,self.pos as int);
        let ghost mut current=choose|v:Level| level_at(b,self.pos as int,v);
        let ghost mut shadows=Seq::<Option<Level>>::empty();
        proof {if enabled {assert(level_at(b,self.pos as int,current));
            assert(level_bytes(current)+tail_bytes(shadows) =~= level_bytes(current));}}""",
    )
    outer = "self.consumed()==old(self).consumed()+open_level_bytes(frames@),"
    start = "enabled ==> same_frames(frames@,shadows) && begins(b,self.pos as int,level_bytes(current)+tail_bytes(shadows)),"
    code = code.replace(
        outer + " {", outer + start + " decreases self.bytes.len()-self.pos {", 1
    )
    code = replace_once(
        code,
        "let mut value = match",
        """let ghost iteration=self.pos;
            proof {if enabled {expose_level(b,self.pos as int,current,tail_bytes(shadows));}}
            let mut value = match""",
    )
    code = replace_once(
        code,
        "frames.push(DecFrame::Successor);",
        """proof {if enabled {
                        push_frame(frames@,shadows,DecFrame::Successor,None);
                        shadows=shadows.push(None);current=*current->Successor_0;
                    }}
                    frames.push(DecFrame::Successor);""",
    )
    code = replace_once(
        code,
        "frames.push(DecFrame::MaximumLeft);",
        """proof {if enabled {
                        let right=*current->Maximum_1;
                        push_frame(frames@,shadows,DecFrame::MaximumLeft,Some(right));
                        shadows=shadows.push(Some(right));current=*current->Maximum_0;
                    }}
                    frames.push(DecFrame::MaximumLeft);""",
    )
    code = replace_once(
        code,
        "loop invariant_except_break self.valid(),",
        """loop invariant_except_break
                self.pos>iteration,enabled ==> same_frames(frames@,shadows) && begins(b,self.pos as int,tail_bytes(shadows)),
                self.valid(),""",
    )
    code = replace_once(
        code,
        outer + " {\n                let ghost prior=frames@;",
        outer
        + start
        + """ self.pos>iteration, decreases frames.len() {
                let ghost prior=frames@;let ghost previous=shadows;
                proof {if enabled && frames.len()>0 {
                    pop_frame(frames@,shadows);shadows=shadows.drop_last();
                }}""",
    )
    code = replace_once(
        code,
        "frames.push(DecFrame::MaximumRight(value));",
        """proof {if enabled {
                            current=previous.last().unwrap();
                            push_frame(frames@,shadows,DecFrame::MaximumRight(value),None);
                            shadows=shadows.push(None);
                        }}
                        frames.push(DecFrame::MaximumRight(value));""",
    )
    return code


def augment(code, compiler):
    code = method(
        code,
        "octet",
        "word",
        lambda s: post(s, "old(self).pos<old(self).bytes.len() ==> r.is_ok()"),
    )
    code = method(
        code,
        "word",
        "count",
        lambda s: post(s, "old(self).pos+4<=old(self).bytes.len() ==> r.is_ok()"),
    )
    code = replace_once(
        code,
        "#[verifier::exec_allows_no_decreases_clause]\n    fn level(",
        "#[verifier::loop_isolation(false)]\n    #[verifier::allow_complex_invariants]\n    fn level(",
    )
    code = method(code, "level", "sort", level)
    code = method(
        code,
        "count",
        "level",
        lambda s: post(
            s,
            "old(self).pos+4<=old(self).bytes.len() && wire_word(old(self).bytes@,old(self).pos as int)<=old(self).bytes.len()-old(self).pos-4 ==> r.is_ok()",
        ),
    )
    code = method(
        code,
        "sort",
        "levels",
        lambda s: replace_once(
            post(
                s, "possible_sort(old(self).bytes@,old(self).pos as int) ==> r.is_ok()"
            ),
            "match self.octet()?",
            "proof {if possible_sort(self.bytes@,self.pos as int) {sort_ready(self.bytes@,self.pos as int);}} match self.octet()?",
        ),
    )
    code = method(code, "levels", "declaration_kind", lists)
    code = replace_once(
        code,
        "    fn levels(&mut self)",
        "    #[verifier::rlimit(30)]\n    #[verifier::loop_isolation(false)]\n    fn levels(&mut self)",
    )
    code = method(
        code,
        "index",
        "read_pi",
        lambda s: post(
            s,
            "valid_index(old(self).bytes@,old(self).pos as int,handles.len() as nat) ==> r.is_ok()",
        ),
    )
    table = row_table(compiler)
    compounds = [
        (name, fields)
        for name, (_, fields) in table.items()
        if fields and name != "Variable"
    ]
    for i, (name, fields) in enumerate(compounds):
        following = (
            "read_" + compounds[i + 1][0].lower() if i + 1 < len(compounds) else "node"
        )
        count = len(fields)

        def field_contract(s, fields=fields, count=count):
            s = post(
                s,
                f"child_words(old(self).bytes@,old(self).pos as int,handles.len() as nat,{count}) ==> r.is_ok()",
            )
            checks = " ".join(
                f"assert(child_ok(self.bytes@,self.pos as int,handles.len() as nat,{j}));"
                for j in range(count)
            )
            point = f"let {fields[0]}=self.index(handles)?;"
            return replace_once(
                s,
                point,
                f"proof {{if child_words(self.bytes@,self.pos as int,handles.len() as nat,{count}) {{{checks}}}}}\n        "
                + point,
            )

        code = method(code, "read_" + name.lower(), following, field_contract)
    start = code.index("    fn node(&mut self,handles:")
    end = code.index("fn decoded_empty(", start)
    node = post(
        code[start:end],
        "possible_row(old(self).bytes@,old(self).pos as int,handles.len() as nat) ==> r.is_ok()",
    )
    node = replace_once(
        node,
        "proof {reveal(edges);}",
        "proof {reveal(edges); if possible_row(self.bytes@,self.pos as int,handles.len() as nat) {node_ready(self.bytes@,self.pos as int,handles.len() as nat);}}",
    )
    code = code[:start] + node + code[end:]
    code = table_reader(code)
    defs = (HERE / "read_written.rs.in").read_text(encoding="utf8")
    widths = [
        f"{tag}=>Some({len(fields)}),"
        for key, (tag, fields) in table.items()
        if key != "Variable"
    ]
    arms = ["Term::Dummy|Term::Variable(_)=>{},"]
    arms += [
        "Term::" + key + ("{..}" if fields else "") + "=>{},"
        for key, (_, fields) in table.items()
        if key != "Variable"
    ]
    return (
        code
        + "\n"
        + replace_once(
            replace_once(defs, "@@WIDTHS@@", "\n".join(widths)),
            "@@WIDTH_ARMS@@",
            "\n".join(arms),
        )
    )


def lists(code):
    code = post(
        code, "possible_list(old(self).bytes@,old(self).pos as int) ==> r.is_ok()"
    )
    code = replace_once(
        code,
        "let count=self.count()?;",
        """let ghost b=self.bytes@;
        let ghost valid=possible_list(b,self.pos as int);
        let ghost xs=choose|x:Seq<Level>| list_at(b,self.pos as int,x);
        proof {if valid {list_ready(b,self.pos as int,xs);}}
        let count=self.count()?;""",
    )
    code = replace_once(
        code,
        "values.len()==i,",
        """values.len()==i,
                valid ==> count==xs.len() && values@==xs.take(i as int) && begins(b,self.pos as int,level_list_bytes(xs.skip(i as int))),
                """,
    )
    code = replace_once(
        code,
        "values.push(self.level()?);",
        """let ghost pos=self.pos as int;
            let ghost rest=xs.skip(i as int);
            proof {if valid {
                list_head(rest);assert(rest.first()==xs[i as int]);
                split_begin(b,pos,level_bytes(rest.first()),level_list_bytes(rest.skip(1)));
                assert(level_at(b,pos,rest.first()));
                assert(level_possible(b,pos));
            }}
            values.push(self.level()?);
            proof {if valid {
                consumed_level(b,pos,self.pos as int,rest.first(),values@.last());
                assert(xs.take(i+1) =~= earlier.push(rest.first()));
                assert(rest.skip(1) =~= xs.skip(i+1));
            }}""",
    )
    return code


def table_reader(code):
    # Pick any writer description that starts at this offset. The row
    # alignment theorem fixes each next offset independently of its handles.
    start = code.index("fn decode_rows(")
    stop = code.index("fn decoded_root(", start)
    rows = post(
        code[start:stop],
        "has_plan(old(input).bytes@,old(input).pos as int,node_count as nat) ==> r.is_ok()",
    )
    rows = replace_once(
        rows,
        "let mut arena=decoded_empty();",
        """let ghost b=input.bytes@;
    let ghost origin=input.pos as int;
    let ghost active=has_plan(b,origin,node_count as nat);
    let ghost plan=choose|s:RowPlan| row_plan(b,origin,node_count as nat,s);
    let mut arena=decoded_empty();""",
    )
    rows = replace_once(
        rows,
        "invariant input.valid(),",
        """invariant
            active ==> row_plan(b,origin,node_count as nat,plan) && input.pos==plan.2[i as int],
            input.valid(),""",
    )
    rows = replace_once(
        rows,
        "let term=input.node(&handles)?;",
        """let ghost begin=input.pos as int;
        proof {if active {
            assert(plan_slot(b,plan,i as int));
            assert(plan.0.take(i as int).len()==i);
            assert(possible_row(b,begin,handles.len() as nat));
        }}
        let term=input.node(&handles)?;
        proof {if active {
            aligned_rows(plan.1[i as int],term,b,begin,plan.2[i+1],input.pos as int,
                plan.0.take(i as int),handles@);
        }}""",
    )
    return code[:start] + rows + code[stop:]


def check_for_written_rows(verus, compiler, out, complete):
    """Run against the receiver and trailer just generated for this compiler."""
    bounded = complete.rstrip()
    if not bounded.endswith("}"):
        raise ValueError("Expected the complete physical decoder and trailer")
    verified = augment(bounded[:-1], compiler) + "\n}\n"
    verify_case(verus, out, "read_written_rows", verified)
    controls = (
        (
            "reject_exact_count",
            "if count>self.bytes.len()-self.pos",
            "if count>=self.bytes.len()-self.pos",
            "DecInput::count",
        ),
        (
            "reject_maximum",
            "value = Level::Maximum(Box::new(left), Box::new(value));",
            "return Err(CodecError{});",
            "DecInput::level",
        ),
        (
            "reject_valid_apply",
            "5=>self.read_apply(handles),",
            "5=>Err(CodecError{}),",
            "DecInput::node",
        ),
        (
            "reject_nonempty_table",
            "let mut arena=decoded_empty();",
            "if node_count>0 {return Err(CodecError{});} let mut arena=decoded_empty();",
            "decode_rows",
        ),
    )
    for name, old, new, function in controls:
        verify_case(
            verus,
            out,
            name,
            replace_once(verified, old, new),
            "error: postcondition not satisfied",
            function=function,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument(
        "--base",
        required=True,
        type=Path,
        help="decoded_arena.rs from soundness.decoding.check",
    )
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    version = subprocess.check_output([args.verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError("Expected the pinned Verus compiler")
    from soundness.decoding.check import fragment, writer_header, writer_trailer
    from soundness.key_framing.source import reviewed_sources

    complete = args.base.read_text(encoding="utf-8")
    envelope = reviewed_sources(args.compiler)["envelope"]
    pinned = "\n".join(
        (
            fragment(args.compiler),
            writer_header(args.compiler),
            writer_trailer(envelope),
            "}\n",
        )
    )
    if not complete.endswith(pinned):
        raise ValueError(
            "The supplied decoder and writer trailer differ from the pinned source projection"
        )
    check_for_written_rows(args.verus, args.compiler, args.out, complete)
