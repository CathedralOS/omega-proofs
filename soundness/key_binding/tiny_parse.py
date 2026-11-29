"""Prove what the concrete certificate parser returns for the small canonical frames."""

from pathlib import Path

from soundness.application.check import change
from soundness.verus_run import verify_case


def in_function(src, start, next_fn, before, after):
    left, tail = src.split(start, 1)
    body, right = tail.split(next_fn, 1)
    return left + start + change(body, before, after) + next_fn + right


def attach(source):
    code = source
    valid = "ensures final(self).valid(),final(self).bytes==old(self).bytes,"
    parsed = "field_at(old(self).bytes@,old(self).pos as int)"
    for start, end, result in (
        ("fn word(&mut self)", "fn count(&mut self)", "v==n as u32"),
        ("fn count(&mut self)", "fn level(&mut self)", "v==n as usize"),
        ("fn index(&mut self,handles:", "fn read_pi", "v==handles@[n as int]"),
    ):
        code = in_function(
            code,
            start,
            end,
            valid,
            valid
            + f"\n            r matches Ok(v) ==> {parsed} matches Some(n) ==> {result},",
        )
    # The standard library specifies the generic conversion through an opaque
    # bijection. Rust's const evaluator also establishes its three literal cases.
    # The projection's mismatch branch cannot occur in the compiled Rust.
    cases = range(3)
    patterns = ",".join(
        f"[{n},0,0,0] if n!={n}" + "=>return Err(CodecError{})" for n in cases
    )
    code = change(
        code,
        "let n=u32::from_le_bytes(octets);",
        "let n=u32::from_le_bytes(octets);\n"
        + "        match octets {"
        + patterns
        + ",_=>{}}",
    )
    code += (
        "\nconst _: () = {\n"
        + "\n".join(
            f"    assert!(u32::from_le_bytes([{n},0,0,0])=={n});" for n in cases
        )
        + "\n};\n"
    )
    at = "old(self).bytes@[old(self).pos as int]"
    code = in_function(
        code,
        "fn node(&mut self,handles:",
        "fn decoded_empty",
        valid,
        valid
        + f"\n            r matches Ok(t) ==> tiny_tag({at}) ==> final(self).pos==old(self).pos+1 && t==tiny_term({at}),",
    )
    code = change(
        code,
        "        r matches Ok(h) ==> syntax_set(&a).contains(h),",
        """        r.is_ok() ==> final(input).pos==old(input).pos+4,
        r matches Ok(h) ==> field_at(old(input).bytes@,old(input).pos as int) matches Some(n)
            ==> physical(h)==handles@[n as int],
        r matches Ok(h) ==> syntax_set(&a).contains(h),""",
    )
    cond = "tiny_payloads(old(input).bytes@,old(input).pos as int,node_count as int)"

    def rows(n, hs, a):
        return (
            f"forall|k:int| 0<=k<{n} ==> #[trigger] parsed_row(&{a},{hs}@,k)"
            "==tiny_tree(old(input).bytes@[old(input).pos+k])"
        )

    code = change(
        code,
        "        r matches Ok(pair) ==> pair.0.terms.valid_metadata() && all_known",
        f"""        r matches Ok(pair) ==> {cond} ==> final(input).pos==old(input).pos+node_count
            && ({rows("node_count", "pair.1", "pair.0.terms")}),
        r matches Ok(pair) ==> pair.0.terms.valid_metadata() && all_known""",
    )
    code = change(
        code,
        "invariant input.valid(),input.bytes==old(input).bytes,handles.len()==i,",
        f"""invariant input.valid(),input.bytes==old(input).bytes,handles.len()==i,
            {cond} ==> input.pos==old(input).pos+i && ({rows("i", "handles", "arena.terms")}),""",
    )
    code = change(
        code,
        "        let term=input.node(&handles)?;",
        f"""        proof {{if {cond} {{assert(tiny_tag(input.bytes@[old(input).pos+i as int]));}}}}
        let term=input.node(&handles)?;""",
    )
    code = change(
        code,
        "        handles.push(h);\n        proof {\n            assert forall|j:int|",
        f"""        handles.push(h);
        proof {{
            if {cond} {{
                atom_written(&pre,&arena.terms,h,old(input).bytes@[old(input).pos+i as int],term);
                assert forall|k:int| 0<=k<handles.len() implies #[trigger] parsed_row(&arena.terms,handles@,k)==tiny_tree(old(input).bytes@[old(input).pos+k]) by {{
                    if k<i {{
                        let q=old_handles[k];assert(old_handles.contains(q));assert(known(&pre,q));
                        assert(parsed_row(&pre,old_handles,k)==tiny_tree(old(input).bytes@[old(input).pos+k]));
                    }}
                }}
            }}
            assert forall|j:int|""",
    )
    code = change(
        code,
        "    let mut input=DecInput{bytes,pos:0};",
        """    let ghost b=bytes@;
    let ghost tiny=tiny_read(b).is_some();
    proof {if tiny {tiny_layout(b);}}
    let mut input=DecInput{bytes,pos:0};""",
    )
    code = change(
        code,
        "    let signature_count=input.count()?;",
        """    proof {if tiny {assert(input.pos==18+row_count(b));}}
    let signature_count=input.count()?;""",
    )
    for name, invariant, offset in (
        ("signature", "signature", 22),
        ("context", "context", 26),
    ):
        code = change(
            code,
            f"for i in iter:0..{name}_count\n        invariant input.valid(),input.bytes==bytes,",
            f"""for i in iter:0..{name}_count
        invariant input.valid(),input.bytes==bytes,
            tiny ==> input.pos=={offset}+row_count(b) && {name}.len()==0,""",
        )
    code = change(
        code,
        "    Ok((decoded,input.bytes.len()-input.pos))",
        """    proof {
        if tiny {
            let n=row_count(b);
            assert(parsed_row(&a,handles@,0)==tiny_tree(b[18]));
            assert(parsed_row(&a,handles@,n-1)==tiny_tree(wanted_tag(b))) by {
                if n==1 {} else {assert(n==2);}
            }
            assert(value(decoded).signature =~= seq![]);
            assert(value(decoded).context =~= seq![]);
            assert(value(decoded)==tiny_judgment(b[18],wanted_tag(b)));
        }
    }
    Ok((decoded,input.bytes.len()-input.pos))""",
    )
    code = change(
        code,
        "        r matches Ok(pair) ==> pair.0.arena.terms.valid_metadata()",
        """        r matches Ok(pair) ==> tiny_read(bytes@).is_some() ==> pair.1==0
        && tiny_read(bytes@)==Some(value(pair.0)) && tiny_shape(value(pair.0)),
        r matches Ok(pair) ==> pair.0.arena.terms.valid_metadata()""",
    )
    code = change(
        code,
        "    if remaining != 0 {",
        """    proof {
        if tiny_read(bytes@).is_some() {
            // The parser determines the physical rows before the receipt is
            // re-encoded. This excludes the general writer at this call.
            assert(tiny_shape(judgment(value.arena,value.certificate)));
        }
    }
    if remaining != 0 {""",
    )
    code = change(
        code,
        "    if !decoded.certificate.context.is_empty() ||",
        """    proof {
        if tiny_read(certificate@).is_some() {
            let witness=value(decoded);
            tiny_layout(certificate@);
            assert(tiny_shape(witness));
            // Projecting the expected root into both positions retains the
            // concrete writer for the receiver's second encoding.
            assert(tiny_shape(carrier(witness)));
        }
    }
    if !decoded.certificate.context.is_empty() ||""",
    )
    code = change(
        code,
        "    ensures r is Ok ==> structural_read((r->Ok_0)@)==Some(carrier(judgment(*arena,*certificate)))",
        """    ensures r is Ok ==> structural_read((r->Ok_0)@)==Some(carrier(judgment(*arena,*certificate))),
        tiny_shape(carrier(judgment(*arena,*certificate))) ==> r.is_ok() &&
            tiny_read((r->Ok_0)@)==Some(carrier(judgment(*arena,*certificate)))""",
    )
    code = change(
        code,
        "    ensures r is Ok ==> attached(*actual,expected_source_identity@,expected_carrier_key@,value(r->Ok_0))",
        """    ensures r.is_ok() && tiny_receipt(*actual).is_some() ==> tiny_read(expected_carrier_key@).is_some(),
        r is Ok ==> attached(*actual,expected_source_identity@,expected_carrier_key@,value(r->Ok_0))""",
    )
    code = change(
        code,
        "    ensures r is Ok ==> authorized(*actual,expected_source_identity@,expected_carrier_key@,granted_assumptions@)",
        """    ensures r.is_ok() && tiny_receipt(*actual).is_some() ==> tiny_read(expected_carrier_key@).is_some(),
        r is Ok ==> authorized(*actual,expected_source_identity@,expected_carrier_key@,granted_assumptions@)""",
    )
    code = change(
        code,
        "    ensures r.is_ok() ==> match tiny_read(key@) {",
        """    ensures r.is_ok() && tiny_receipt(*actual).is_some() ==> {
            &&& tiny_receipt(*actual)==Some(tiny_frame(11,10)) || tiny_receipt(*actual)==Some(tiny_frame(12,10))
            &&& key@==tiny_frame(10,10)
            &&& requested(*actual,source@,tiny_judgment(10,10),grants@)
        },
        r.is_ok() ==> match tiny_read(key@) {""",
    )
    code = change(
        code,
        "    proof {if verdict.is_ok() {\n        if let Some(wanted)=tiny_read(key@)",
        """    proof {if verdict.is_ok() {
        if tiny_receipt(*actual).is_some() {tiny_wire_verdict(*actual,source@,key@,grants@);}
        if let Some(wanted)=tiny_read(key@)""",
    )
    stage = (Path(__file__).parent / "tiny_parse.rs.in").read_text(encoding="utf8")
    return code + "\nverus! {\n" + stage + "\n}\n"


def check_controls(verus, program, out):
    controls = (
        (
            "decode_witness_as_goal",
            "let decoded=DecodedCertificate{arena,certificate:Certificate{signature,level_arity,context,term,expected}}",
            "let decoded=DecodedCertificate{arena,certificate:Certificate{signature,level_arity,context,term,expected:term}}",
            "assert(value(decoded)==tiny_judgment",
            "parse_certificate",
        ),
        (
            "drop_physical_rows_before_encoding",
            "&& tiny_read(bytes@)==Some(value(pair.0)) && tiny_shape(value(pair.0)),",
            ",",
            "assert(tiny_shape(judgment(value.arena,value.certificate)))",
            "decode_mathematical_certificate",
        ),
        (
            "reverse_word_bytes",
            "let n=u32::from_le_bytes(octets);",
            "let n=u32::from_le_bytes([octets[3],octets[2],octets[1],octets[0]]);",
            "v==wire_word",
            "DecInput::word",
        ),
    )
    for name, before, after, diagnostic, function in controls:
        verify_case(
            verus,
            out,
            name,
            change(program, before, after),
            diagnostic,
            function=function,
        )
