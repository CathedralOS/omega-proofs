"""Verify the two PSICORE term rows containing inline universe syntax."""

import os
import re
import subprocess
from pathlib import Path

from soundness.key.check import WIRE, primitive_bodies
from soundness.level_substitution.check import annotated as annotated_mapping
from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import KERNEL
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def annotate_encoder(body):
    body = replace_once(
        body,
        "        let mut pending",
        """        broadcast use {vstd::seq::group_seq_axioms, vstd::seq_lib::group_seq_properties};
        let ghost original = writer.bytes@;
        let mut pending""",
    )
    body = replace_once(
        body,
        "let mut pending = vec![&level];",
        """let mut pending = vec![&level];
        proof { let empty=Seq::<&Level>::empty(); stack_empty(empty); stack_push(empty,&level); assert(pending@ =~= empty.push(&level)); }""",
    )
    body = replace_once(
        body,
        "while let Some(level) = pending.pop() {",
        """loop
            invariant writer.bytes@ + stack_bytes(pending@) == original + wire(&level),
            decreases stack_bytes(pending@).len(),
        {
            let ghost before=pending@;
            let Some(level) = pending.pop() else { proof {stack_empty(before);} break; };
            assert(before =~= pending@.push(level));
            proof {stack_push(pending@,level); lemma_auto_spec_u32_to_from_le_bytes();}
            let ghost rest=pending@;
            let ghost previous=writer.bytes@;
            assert(stack_bytes(before) == wire(level) + stack_bytes(pending@));""",
    )
    for child in ["inner", "right", "left"]:
        body = replace_once(
            body,
            f"pending.push({child});",
            f"proof {{ stack_push(pending@,{child}); }} pending.push({child});",
        )
    body = replace_once(
        body,
        "            }\n        }\n        Ok",
        """            }
            assert(writer.bytes@ + stack_bytes(pending@) =~= previous + (wire(level) + stack_bytes(rest)));
            assert(writer.bytes@.len() > previous.len());
        }
        Ok""",
    )
    return body


def annotate_decoder(body, frame):
    body = replace_once(body, frame, "")
    body = replace_once(
        body,
        "        let mut frames",
        """        broadcast use {vstd::seq::group_seq_axioms, vstd::seq_lib::group_seq_properties};
        proof {lemma_auto_spec_u32_to_from_le_bytes();}
        let ghost mut todo=expected;
        let ghost mut trail=Seq::<Edge>::empty();
        let mut frames""",
    )
    body = replace_once(
        body,
        "        loop {\n            let mut value",
        """        loop
            invariant
                aligned(frames@,trail), plug(todo,trail)==expected,
                reader.bytes==old(reader).bytes, reader.offset<=reader.bytes.len(),
                unread(reader)==wire(&todo) + after(trail) + suffix,
            decreases reader.bytes.len() - reader.offset,
        {
            proof {prefix_shape(&todo);}
            let ghost prior=reader.offset;
            let ghost bytes_before=unread(reader);
            assert(bytes_before[0]==wire(&todo)[0]);
            assert(reader.bytes@[prior as int]==bytes_before[0]);
            let mut value""",
    )
    body = replace_once(
        body,
        "let mut value = match reader.u8()? {",
        """let tag=reader.u8()?;
            assert(tag==wire(&todo)[0]);
            assert(unread(reader) =~= bytes_before.skip(1));
            let mut value = match tag {""",
    )
    for tag, variant in [(1, "Constant"), (2, "Parameter")]:
        original = f"{tag} => Level::{variant}(reader.u32()?),"
        body = replace_once(
            body,
            original,
            f"""{tag} => {{
                    let ghost n=todo->{variant}_0;
                    assert(reader.bytes@.subrange(prior as int+1,prior as int+5) =~= le(n));
                    Level::{variant}(reader.u32()?)
                }},""",
        )
    body = replace_once(
        body,
        "frames.push(Frame::Successor);",
        """frames.push(Frame::Successor);
                    proof {
                        extend(*todo->Successor_0,trail,Edge::Succ);
                        trail=trail.push(Edge::Succ); todo=*todo->Successor_0;
                        assert(unread(reader) =~= wire(&todo)+after(trail)+suffix);
                    }""",
    )
    body = replace_once(
        body,
        "frames.push(Frame::MaximumLeft);",
        """frames.push(Frame::MaximumLeft);
                    proof {
                        extend(*todo->Maximum_0,trail,Edge::Left(*todo->Maximum_1));
                        trail=trail.push(Edge::Left(*todo->Maximum_1)); todo=*todo->Maximum_0;
                        assert(unread(reader) =~= wire(&todo)+after(trail)+suffix);
                    }""",
    )
    body = replace_once(
        body,
        "            loop {\n                match frames.pop() {",
        """            assert(unread(reader) =~= after(trail) + suffix);
            loop
                invariant
                    aligned(frames@,trail), plug(value,trail)==expected,
                    reader.bytes==old(reader).bytes, reader.offset<=reader.bytes.len(),
                    reader.offset>prior, unread(reader)==after(trail)+suffix,
                decreases frames.len(),
            {
                let ghost prev=frames@;
                let ghost path=trail;
                match frames.pop() {""",
    )
    body = replace_once(
        body,
        "Some(Frame::Successor) => value = Level::Successor(Box::new(value)),",
        """Some(Frame::Successor) => {
                        assert(fits(&prev.last(), &path.last()));
                        value = Level::Successor(Box::new(value));
                        proof {trail=path.drop_last();}
                    }""",
    )
    body = replace_once(
        body,
        "frames.push(Frame::MaximumRight(value));",
        """assert(fits(&prev.last(), &path.last()));
                        proof {
                            todo=path.last()->Left_0;
                            assert(path =~= path.drop_last().push(Edge::Left(todo)));
                            extend(value,path.drop_last(),Edge::Left(todo));
                            extend(todo,path.drop_last(),Edge::Right(value));
                            trail=path.drop_last().push(Edge::Right(value));
                            assert(unread(reader) =~= wire(&todo)+after(trail)+suffix);
                        }
                        frames.push(Frame::MaximumRight(value));""",
    )
    body = replace_once(
        body,
        "value = Level::Maximum(Box::new(left), Box::new(value));",
        """assert(fits(&prev.last(), &path.last()));
                        value = Level::Maximum(Box::new(left), Box::new(value));
                        proof {trail=path.drop_last();}""",
    )
    return body


def prepare(compiler, expanded):
    primitive = (
        (HERE.parent / "key" / "rows.rs.in")
        .read_text(encoding="utf-8")
        .split("type TermHandle = usize;")[0]
    )
    for key, body in primitive_bodies(compiler).items():
        primitive = replace_once(primitive, "@@" + key + "@@", body)
    primitive = replace_once(
        primitive,
        "enum CodecError {",
        "enum CodecError { CollectionTooLong(&'static str), InvalidTag(&'static str,u8),",
    )
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    wire = (compiler / WIRE / "src/term_wire.rs").read_text(encoding="utf-8")
    contract = (compiler / WIRE / "encoding.md").read_text(encoding="utf-8")
    fields = {
        "certificate-term-tags": [
            "| 2 | Sort | sort row |",
            "| 20 | Constant | `u32` declaration index + counted level arguments |",
        ],
        "certificate-sort-tags": ["| 1 | Type | level |", "| 2 | Strict | level |"],
        "certificate-level-tags": [
            "| 1 | Constant | `u32` value |",
            "| 2 | Parameter | `u32` index |",
            "| 3 | Successor | level |",
            "| 4 | Maximum | level + level |",
        ],
    }
    for marker, required in fields.items():
        table = (
            contract.split("<!-- " + marker + " -->", 1)[1]
            .split("\n\n", 1)[0]
            .splitlines()
        )
        if any(table.count(row) != 1 for row in required):
            raise ValueError(f"The declared {marker} wire contract changed")
    enum = unique_match(term, r"^(pub enum Level \{.*?^\})")
    sort = unique_match(term, r"^(pub enum Sort \{.*?^\})")
    enc = unique_match(
        wire,
        r"fn encode_level\(writer: &mut Writer, level: Level\) -> Result<\(\), CodecError> (\{.*?^    \})",
    )
    dec = unique_match(
        wire,
        r"fn decode_level\(reader: &mut Reader<'_>\) -> Result<Level, CodecError> (\{.*?^    \})",
    )
    local = unique_match(dec, r"(enum Frame \{.*?^        \})")
    template = (HERE / "codec.rs.in").read_text(encoding="utf-8")
    for key, v in {
        "PRIMITIVES": primitive,
        "LEVEL": enum,
        "SORT": sort,
        "FRAME": local,
        "ENCODE": annotate_encoder(enc),
        "DECODE": annotate_decoder(dec, local),
    }.items():
        template = replace_once(template, "@@" + key + "@@", v)
    return replace_once(
        template, "@@ROWS@@", rows(compiler, term, wire, enum, expanded)
    )


def rows(compiler, term, wire, enum, expanded):
    primitive = (compiler / WIRE.parent / "declaration-encoding/src/wire.rs").read_text(
        encoding="utf-8"
    )
    mapping = (
        annotated_mapping(compiler)
        .split(enum, 1)[1]
        .split("spec fn argument(args:", 1)[0]
    )
    # Keep the two represented term payloads aligned with the full kernel enum.
    layout = unique_match(term, r"(pub enum Term \{.*?^\})")
    for pattern in (
        r"^    (Sort\(Sort\),)$",
        r"^    (Constant \{\s*declaration: u32,\s*levels: Vec<Level>,\s*\},)$",
    ):
        unique_match(layout, pattern)
    accessor = unique_match(term, r"pub fn level\(&self\) -> Level (\{.*?^    \})")
    encode_sort = unique_match(
        wire,
        r"fn encode_sort\(writer: &mut Writer, sort: Sort\) -> Result<\(\), CodecError> (\{.*?^    \})",
    )
    decode_sort = unique_match(
        wire,
        r"fn decode_sort\(reader: &mut Reader<'_>\) -> Result<Sort, CodecError> (\{.*?^    \})",
    )
    decode_sort = replace_once(
        decode_sort,
        "Ok(match reader.u8()? {",
        """broadcast use {vstd::seq::group_seq_axioms, vstd::seq_lib::group_seq_properties};
        let ghost before=unread(reader);
        let ghost tag_bytes=sort_bytes(expected).take(1);
        proof {
            assert(tag_bytes.len()==1);
            assert(before =~= tag_bytes + (wire(&sort_level(expected))+tail));
            read_prefix(reader.bytes@,reader.offset as int,tag_bytes,wire(&sort_level(expected))+tail);
            assert(reader.bytes@[reader.offset as int]==tag_bytes[0]);
        }
        let tag=reader.u8()?;
        assert(tag==sort_bytes(expected)[0]);
        assert(unread(reader) =~= wire(&sort_level(expected))+tail);
        Ok(match tag {""",
    ).replace(
        "decode_level(reader)?",
        "decode_level(reader,Ghost(sort_level(expected)),Ghost(tail))?",
    )
    sort_arm = unique_match(
        wire, r"(Term::Sort\(sort\) => \{\n\s+node\.u8.*?^                    \})"
    )
    const_arm = unique_match(
        wire,
        r"(Term::Constant \{ declaration, levels \} => \{\n\s+node\.u8.*?^                    \})",
    )
    guard_row_dispatch(expanded, sort_arm, const_arm, wire)
    const_arm = replace_once(
        const_arm,
        "for level in levels {",
        """let ghost xs=levels@;
                        let ghost base=node.bytes@;
                        assert(xs.skip(0) =~= xs);
                        for level in iter: levels
                            invariant node.bytes@ + argument_bytes(xs.skip(iter.index())) == base+argument_bytes(xs),
                        {
                            proof {argument_step(xs,iter.index());}""",
    )
    rsort = unique_match(wire, r"(2 => Term::Sort\(decode_sort\(reader\)\?\),)")
    rsort = replace_once(
        rsort,
        "Term::Sort(decode_sort(reader)?)",
        """{
            assert(expected is Sort);
            assert(unread(reader) =~= sort_bytes(expected->Sort_0)+tail);
            Term::Sort(decode_sort(reader,Ghost(expected->Sort_0),Ghost(tail))?)
        }""",
    )
    rconst = unique_match(wire, r"(20 => Term::Constant \{.*?^                    \},)")
    rconst = replace_once(
        rconst,
        "20 => Term::Constant {",
        """20 => {
            assert(expected is Constant);
            let ghost xs=expected->Constant_levels@;
            let ghost d=expected->Constant_declaration;
            assert(reader.bytes@.subrange(offset as int+1,offset as int+5) =~= le(d));
            Term::Constant {""",
    )
    rconst = (
        replace_once(
            rconst,
            "decode_counted(reader, decode_level)?",
            """{
                    assert(unread(reader) =~= le(xs.len() as u32)+argument_bytes(xs)+tail);
                    decode_counted(reader,Ghost(xs),Ghost(tail))?
                }""",
        ).removesuffix(",")
        + "},"
    )
    length = unique_match(
        primitive,
        r"pub fn len\(&mut self, label: &'static str, len: usize\) -> Result<\(\), CodecError> (\{.*?^    \})",
    )
    remaining = unique_match(
        primitive, r"pub fn remaining\(&self\) -> usize (\{.*?^    \})"
    )
    count = unique_match(
        primitive,
        r"pub fn count\(&mut self\) -> Result<u32, CodecError> (\{.*?^    \})",
    )
    bounded = unique_match(
        primitive,
        r"pub fn bounded_count\(.*?\) -> Result<usize, CodecError> (\{.*?^\})",
    )
    bounded = replace_once(
        bounded,
        "let count = reader.count()?;",
        """broadcast use {vstd::seq::group_seq_axioms, vstd::seq_lib::group_seq_properties};
    proof {lemma_auto_spec_u32_to_from_le_bytes();}
    let ghost offset=reader.offset;
    proof {read_prefix(reader.bytes@,reader.offset as int,le(n),tail);}
    assert(reader.bytes@.subrange(offset as int,offset as int+4) =~= le(n));
    let count = reader.count()?;
    assert(unread(reader) =~= tail);""",
    )
    counted = unique_match(
        primitive,
        r"pub fn decode_counted<T>\(.*?\) -> Result<Vec<T>, CodecError> (\{.*?^\})",
    )
    counted = replace_once(
        counted,
        "let count = bounded_count(reader, 1)?;",
        """broadcast use {vstd::seq::group_seq_axioms, vstd::seq_lib::group_seq_properties};
    proof {argument_size(xs);}
    assert(unread(reader) =~= le(xs.len() as u32)+(argument_bytes(xs)+tail));
    assert(xs.skip(0) =~= xs);
    let count = bounded_count(reader, 1,Ghost(xs.len() as u32),Ghost(argument_bytes(xs)+tail))?;""",
    )
    counted = replace_once(
        counted,
        "for _ in 0..count {",
        """for i in 0..count
        invariant values@ == xs.take(i as int),
            reader.offset<=reader.bytes.len(),reader.bytes==old(reader).bytes,
            unread(reader)==argument_bytes(xs.skip(i as int))+tail,
    {
        proof {argument_step(xs,i as int);}
        assert(unread(reader) =~= wire(&xs[i as int])+(argument_bytes(xs.skip(i as int+1))+tail));
        assert(values@.push(xs[i as int]) =~= xs.take(i as int+1));""",
    )
    counted = replace_once(
        counted,
        "decode(reader)?",
        "decode_level(reader,Ghost(xs[i as int]),Ghost(argument_bytes(xs.skip(i as int+1))+tail))?",
    )
    template = (HERE / "rows.rs.in").read_text(encoding="utf-8")
    for key, v in {
        "CLONE_PROOF": mapping,
        "LEVEL_ACCESSOR": accessor,
        "ENCODE_SORT": encode_sort,
        "DECODE_SORT": decode_sort,
        "LEN": length,
        "REMAINING": remaining,
        "COUNT": count,
        "BOUNDED": bounded,
        "COUNTED": counted,
        "SORT_ARM": sort_arm,
        "CONST_ARM": const_arm,
        "READ_SORT": rsort,
        "READ_CONST": rconst,
    }.items():
        template = replace_once(template, "@@" + key + "@@", v)
    return template


def guard_row_dispatch(expanded, sort_arm, const_arm, source):
    start = expanded.index("        fn encode_term_row(term: Term,")
    split = expanded.index("        pub(crate) fn decode_term(reader:", start)
    end = expanded.index("        pub fn encode_mathematical_certificate(", split)
    enc, dec = expanded[start:split], expanded[split:end]
    if not re.search(
        r"Result<\(\), CodecError> \{\s*match term \{", enc
    ) or not enc.strip().endswith("Ok(())\n        }"):
        raise ValueError("The encoder no longer dispatches directly on the term")
    if not re.search(r"^            Ok\(match reader\.u8\(\)\? \{", dec, re.MULTILINE):
        raise ValueError("The decoder tag dispatch changed")
    heads = re.findall(r"^                    ([^\s]+) =>", dec, re.MULTILINE)
    if (
        len(heads) != 26
        or heads[-1] != "tag"
        or len(set(heads)) != 26
        or not all(h.isdigit() for h in heads[:-1])
    ):
        raise ValueError("Unexpected decoder tags or wildcard")
    # Macro expansion can change formatting. Require identical token sequences for each selected arm.
    for direct, dispatch in [
        (sort_arm, enc),
        (const_arm, enc),
        (unique_match(source, r"(2 => Term::Sort\(decode_sort\(reader\)\?\),)"), dec),
        (
            unique_match(
                source, r"(20 => Term::Constant \{.*?^                    \},)"
            ),
            dec,
        ),
    ]:
        if "".join(dispatch.split()).count("".join(direct.split())) != 1:
            raise ValueError(
                "The selected row does not occur exactly once in expanded Rust"
            )


def check(verus, compiler, out):
    expanded = subprocess.check_output(
        ["mbx", "rustc", "-p", "terminal-wire", "--lib", "--", "-Zunpretty=expanded"],
        cwd=compiler,
        env=dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST),
        encoding="utf-8",
    )
    code = prepare(compiler, expanded)
    verify_case(verus, out, "key_level_rows", code)
    for name, function, before, changed, diagnostic in CONTROLS:
        source = out / (name + ".rs")
        source.write_text(replace_once(code, before, changed), encoding="utf-8")
        run = subprocess.run(
            [
                verus,
                "--crate-type=lib",
                "--verify-root",
                "--verify-function",
                function,
                source,
            ],
            check=False,
            capture_output=True,
            text=True,
        )
        report = run.stdout + run.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            not run.returncode
            or not re.search(
                r"^verification results:: 0 verified, 1 errors \(partial verification with `--verify-\*`\)$",
                report,
                re.MULTILINE,
            )
            or diagnostic not in report
            or "rlimit) exceeded" in report
        ):
            raise RuntimeError(
                f"Expected {function} to reject {name} at {diagnostic}:\n{report}"
            )


CONTROLS = [
    (
        "zero_parameter",
        "encode_level",
        "writer.u32(*index);",
        "writer.u32(0);",
        "assertion failed",
    ),
    (
        "reverse_maximum_write",
        "encode_level",
        "pending.push(right);\n                    proof { stack_push(pending@,left); } pending.push(left);",
        "pending.push(left);\n                    proof { stack_push(pending@,right); } pending.push(right);",
        "assertion failed",
    ),
    (
        "reverse_maximum_read",
        "decode_level",
        "value = Level::Maximum(Box::new(left), Box::new(value));",
        "value = Level::Maximum(Box::new(value), Box::new(left));",
        "invariant not satisfied",
    ),
    (
        "forget_strict_sort",
        "decode_sort",
        "2 => Sort::Strict(decode_level(",
        "2 => Sort::Type(decode_level(",
        "postcondition not satisfied",
    ),
    (
        "erase_declaration",
        "encode_row",
        "node.u32(declaration);",
        "node.u32(0);",
        "postcondition not satisfied",
    ),
    (
        "empty_argument_count",
        "encode_row",
        'node.len("constant level arguments", levels.len())?;',
        'node.len("constant level arguments", 0)?;',
        "postcondition not satisfied",
    ),
    (
        "reverse_level_arguments",
        "decode_counted",
        "values.push(decode_level(reader,",
        "values.insert(0,decode_level(reader,",
        "invariant not satisfied",
    ),
]
