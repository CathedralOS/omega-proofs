"""Verify what each physical row written by Omega means under its child index map."""

import re
from pathlib import Path

from soundness.key.check import WIRE
from soundness.key_framing import source as framing
from soundness.key_levels.check import HERE as LEVELS
from soundness.key_levels.check import annotate_encoder
from soundness.key_table.check import REVIEWED, fingerprint, sections
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def row_writer(compiler):
    source = (compiler / WIRE / "src/term_wire.rs").read_text(encoding="utf8")
    # fragment() has already checked the independent format table against each
    # constructor's tag and fields. Read the writer operands from its macro.
    framing.contains(
        "writing indexed children",
        source,
        "$(Term::$h_var { $($field),+ } => { node.u8($h_tag); $(node.u32(index_of($field));)+ })*",
    )
    unit, children = re.findall(
        r"simple_math_terms!\s*\{\s*unit:\s*\[(.*?)\],\s*handles:\s*\[(.*?)\]\s*,?\s*\}",
        source,
        re.DOTALL,
    )[0]
    image, edges, writes, helpers = [], [], [], []
    for tag, name in re.findall(r"(\d+)\s*=>\s*(\w+)", unit):
        writes.append(f"Term::{name}=>Ok(vec![{tag}u8]),")
    for tag, name, body in re.findall(r"(\d+)\s*=>\s*(\w+)\s*\{([^}]+)\}", children):
        fields = [x.strip() for x in body.split(",") if x.strip()]
        pattern = "Term::" + name + "{" + ",".join(fields) + "}"
        mapped = ",".join(f"{f}:child_image(m,hs,{f})" for f in fields)
        image.append(f"{pattern}=>Term::{name}{{{mapped}}},")
        indices = " ".join(f"if i=={i} {{}}" for i in range(len(fields)))
        edges.append(
            f"{pattern}=>{{assert forall|i:int| 0<=i<b.len() implies #[trigger] a[i]==(child_image(m,hs,b[i].0),b[i].1) by {{{indices}}}}},"
        )
        put = ["let mut w=RowWriter{bytes:Vec::new()};", f"w.u8({tag});"]
        for i, f in enumerate(fields):
            put.append(f"emit_child_index(&mut w,m,*{f});")
        for i, f in enumerate(fields):
            offset = 1 + 4 * i
            n = f"m@[crate::pair(*{f})]"
            put += [
                f"assert(w.bytes@.subrange({offset},{offset + 4}) =~= vstd::bytes::spec_u32_to_le_bytes({n}));",
                f"proof {{written_word(w.bytes@,{offset},{n});}}",
            ]
        inputs = ",".join(f"{f}:&Handle" for f in fields)
        needs = " && ".join(
            f"m@.contains_key(crate::pair(*{f})) && m@[crate::pair(*{f})]<hs.len()"
            for f in fields
        )
        representative = ",".join(f"{f}:child_image(m@,hs,*{f})" for f in fields)
        result = f"Term::{name}{{{representative}}}"
        helpers.append(f"""fn emit_{name.lower()}({inputs},m:&HashMap<H,u32>,Ghost(hs):Ghost<Seq<Handle>>)->(bytes:Vec<u8>)
            requires obeys_key_model::<H>(),hash_map_inv(m),{needs},
            ensures row_bytes({result},bytes@,0,bytes.len() as int,hs),
            {{broadcast use {{vstd::seq::group_seq_axioms,vstd::seq_lib::group_seq_properties}};
             proof {{vstd::bytes::lemma_auto_spec_u32_to_from_le_bytes();}}
             {" ".join(put)}
             w.bytes
            }}""")
        establish = " ".join(
            f"assert(edges(t)[{i}].0==*{f});" for i, f in enumerate(fields)
        )
        writes.append(
            pattern
            + "=>{"
            + establish
            + f"return Ok(emit_{name.lower()}({','.join(fields)},m,Ghost(hs)));}},"
        )
    stack = (
        (LEVELS / "codec.rs.in")
        .read_text(encoding="utf8")
        .split("spec fn stack_bytes(", 1)[1]
        .split("enum Edge", 1)[0]
    )
    level = "spec fn stack_bytes(" + stack.replace(
        "writer: &mut Writer", "writer: &mut RowWriter"
    )
    block = "{" + framing.body(source, "encode_level") + "}"
    level = level.replace("@@ENCODE@@", annotate_encoder(block)).replace(
        "lemma_auto_spec_u32_to_from_le_bytes();",
        "vstd::bytes::lemma_auto_spec_u32_to_from_le_bytes();",
    )
    template = (HERE / "writer_rows.rs.in").read_text(encoding="utf8")
    for name, value in (
        ("LEVEL_WRITER", level),
        ("IMAGE", "\n".join(image)),
        ("EDGES", "\n".join(edges)),
        ("WRITE_ROWS", "\n".join(writes)),
        ("ROW_HELPERS", "\n".join(helpers)),
    ):
        template = replace_once(template, "@@" + name + "@@", value)
    return template


def producer_parts(bodies):
    # The producer appends a fresh row at count and stores an alias at the
    # previously found index. These two writes have different meanings.
    emit = bodies["byte interning"]
    hit, fresh = re.findall(
        r"self\.by_handle\.insert\(handle, (index|self\.count)\)", emit
    )
    operand = {"index": "index", "self.count": "s.count"}
    table = (HERE / "writer_table.rs.in").read_text(encoding="utf8")
    table = replace_once(table, "@@HIT_INDEX@@", operand[hit])
    table = replace_once(table, "@@FRESH_INDEX@@", operand[fresh])
    envelope = bodies["encode_mathematical_certificate"]
    first, second = re.findall(
        r"term_writer\.encode_term\(certificate\.(term|expected)\)\?", envelope
    )
    stack = (HERE / "writer_stack.rs.in").read_text(encoding="utf8")
    stack = replace_once(stack, "@@FIRST_ROOT@@", first)
    stack = replace_once(stack, "@@SECOND_ROOT@@", second)
    return table + "\n" + stack


def producer_fragment(compiler):
    bodies = sections(compiler)
    for key in (
        "writer initialization",
        "visit/emit scheduler",
        "byte interning",
        "encode_mathematical_certificate",
    ):
        if fingerprint(bodies[key]) != REVIEWED[key]:
            raise ValueError(f"Review the writer projection for {key}")
    return row_writer(compiler) + "\n" + producer_parts(bodies)


def check(verus, compiler, out, reader):
    prefix, close = reader.rsplit("\n}", 1)
    model = prefix + "\n" + producer_fragment(compiler) + "\n}" + close
    verify_case(verus, out, "written_rows", model)
    bodies = sections(compiler)
    producer = producer_parts(bodies)
    for name, section, old, new, function, expected in (
        (
            "fresh_index_for_duplicate",
            "byte interning",
            "self.by_handle.insert(handle, index);\n                return",
            "self.by_handle.insert(handle, self.count);\n                return",
            "emit_table_row",
            "keep_source_indices(",
        ),
        (
            "omit_requested_type",
            "encode_mathematical_certificate",
            "term_writer.encode_term(certificate.expected)?;",
            "term_writer.encode_term(certificate.term)?;",
            "construct_term_table",
            "postcondition not satisfied",
        ),
    ):
        changed = dict(bodies)
        changed[section] = replace_once(bodies[section], old, new)
        verify_case(
            verus,
            out,
            name,
            replace_once(model, producer, producer_parts(changed)),
            expected,
            function=function,
        )
    for name, old, new, function, expected in (
        (
            "write_domain_for_codomain",
            "emit_child_index(&mut w,m,*codomain);",
            "emit_child_index(&mut w,m,*domain);",
            "emit_pi",
            "assert(w.bytes@.subrange(5,9)",
        ),
        (
            "drop_child_visit",
            "pending.push(WriteStep::Visit(pack(es[next].0)));",
            "pending.push(WriteStep::Visit(h));",
            "write_root",
            "invariant not satisfied",
        ),
    ):
        if name == "write_domain_for_codomain":
            head, remaining = model.split("fn emit_pi(", 1)
            pi, tail = remaining.split("fn emit_lambda(", 1)
            mutant = (
                head
                + "fn emit_pi("
                + replace_once(pi, old, new)
                + "fn emit_lambda("
                + tail
            )
        else:
            mutant = replace_once(model, old, new)
        verify_case(verus, out, name, mutant, expected, function=function)
