"""Audit the pinned certificate envelope against the field order used by Framing.lean."""

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ARTIFACT = "source-rust/subsystems/compiler/psi/artifact/"
BLOBS = {
    "wire": (
        "declaration-encoding/src/wire.rs",
        "60512a177ab3dffbdab236b5644d7f088b53ab86",
    ),
    "fields": (
        "declaration-encoding/src/fields.rs",
        "a051b8d7e345de8cfa683b9da892e6c8f6ac220e",
    ),
    "envelope": ("wire/src/term_wire.rs", "28f37f812b8ffa50423f5a3af51187543a498b80"),
}

# A token comparison preserves string literals, identifiers and macro punctuation.
# Each bounded function body is compared in full to reject an extra wire operation.
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\w+|[^\s]')


def tokens(s):
    return TOKEN.findall(s)


def body(src, name, indent="    ", selector=""):
    pattern = rf"^{indent}(?:pub(?:\(\w+\))? )?fn {name}\b{selector}[^{{]*\{{(.*?)^{indent}\}}"
    matches = re.findall(pattern, src, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(
            f"Expected one {name}{selector} definition, found {len(matches)}"
        )
    return matches[0]


def same(label, actual, expected):
    if tokens(actual) != tokens(expected):
        raise ValueError(f"{label} differs from the certificate framing contract")


def contains(label, src, snippet):
    haystack, pattern = tokens(src), tokens(snippet)
    if (
        sum(
            haystack[i : i + len(pattern)] == pattern
            for i in range(len(haystack))
            if haystack[i] == pattern[0]
        )
        != 1
    ):
        raise ValueError(f"{label} differs from the certificate framing contract")


def primitives(w):
    same("writer finish", body(w, "finish"), "self.bytes")
    same("raw byte append", body(w, "bytes"), "self.bytes.extend_from_slice(bytes);")
    same(
        "nested buffer",
        body(w, "nested"),
        "Self { bytes: Vec::new(), role: self.role, closed_types: std::rc::Rc::clone(&self.closed_types), }",
    )
    contains(
        "empty writer buffer",
        w,
        "#[derive(Default)] pub struct Writer { bytes: Vec<u8>,",
    )
    for method, logic in {
        "u8": "self.bytes.push(value);",
        "u16": "self.bytes(&value.to_le_bytes());",
        "u32": "self.bytes(&value.to_le_bytes());",
        "boolean": "self.u8(u8::from(value));",
    }.items():
        same(
            "writer " + method, body(w, method, selector=r"\(&mut self, value:"), logic
        )
    for method, logic in {
        "u8": "Ok(self.array::<1>()?[0])",
        "u16": "Ok(u16::from_le_bytes(self.array()?))",
        "u32": "Ok(u32::from_le_bytes(self.array()?))",
        "boolean": "match self.u8()? { 0 => Ok(false), 1 => Ok(true), value => Err(CodecError::InvalidBoolean(value)), }",
    }.items():
        same("reader " + method, body(w, method, selector=r"\(&mut self\)"), logic)
    same(
        "bounded length write",
        body(w, "len"),
        "self.u32(u32::try_from(len).map_err(|_| CodecError::CollectionTooLong(label))?); Ok(())",
    )
    same("length read", body(w, "count"), "self.u32()")
    same(
        "reader initialization",
        body(w, "new", selector=r"\(bytes:"),
        "Self { bytes, offset: 0, closed_types: crate::EncodedIntegerTypes::default(), }",
    )
    same("remaining bytes", body(w, "remaining"), "self.bytes.len() - self.offset")
    same(
        "reader cursor",
        body(w, "take"),
        """let end = self.offset.checked_add(len).ok_or(CodecError::UnexpectedEnd)?;
        let bytes = self.bytes.get(self.offset..end).ok_or(CodecError::UnexpectedEnd)?;
        self.offset = end; Ok(bytes)""",
    )
    same(
        "fixed read width",
        body(w, "array"),
        "self.take(N)?.try_into().map_err(|_| CodecError::UnexpectedEnd)",
    )
    same(
        "bounded count",
        body(w, "bounded_count", ""),
        """
        debug_assert!( min_element_bytes > 0, "every encoded element occupies at least one byte" );
        let count = reader.count()?; let count = usize::try_from(count).map_err(|_| CodecError::UnexpectedEnd)?;
        if count > reader.remaining() / min_element_bytes { return Err(CodecError::UnexpectedEnd); }
        Ok(count)""",
    )
    same(
        "canonical read",
        body(w, "decode_canonical", ""),
        """
        let mut reader = Reader::new(bytes); let value = decode(&mut reader)?;
        if reader.remaining() != 0 { return Err(CodecError::TrailingBytes(reader.remaining())); }
        if encode(&value)? != bytes { return Err(CodecError::NonCanonicalEncoding); } Ok(value)""",
    )


def kinds(f, e):
    contains(
        "kind field table",
        e,
        """wire_enum! { DeclKind: DeclarationKind, "declaration kind" {
        0 => Ordinary,
        1 => Inductive { num_mutual: U32, mutual_index: U32, num_params: U32, num_constructors: U32 },
        2 => Constructor { inductive: U32, constructor_index: U32 },
        3 => Recursor { inductive: U32 }, } }""",
    )
    macro = f.split("macro_rules! wire_enum {", 1)[1].split(
        "pub use crate::wire_enum;", 1
    )[0]
    same(
        "kind tag and payload write",
        body(macro, "write", "            "),
        """
        match value { $($ty::$variant $(($($tuple_field),+))? $({ $($field),* })? => {
            writer.u8($tag);
            $($(<$tuple_kind as $crate::fields::Field<_>>::write(writer, $tuple_field)?;)+)?
            $($(<$kind as $crate::fields::Field<_>>::write(writer, $field)?;)*)?
        })* $($($refused => return Err($refusal),)+)? } Ok(())""",
    )
    same(
        "kind tag and payload read",
        body(macro, "read", "            "),
        """
        Ok(match reader.u8()? {
            $($tag => $ty::$variant
            $(($(<$tuple_kind as $crate::fields::Field<_>>::read(reader)?),+))?
            $({ $($field: <$kind as $crate::fields::Field<_>>::read(reader)?),* })?, )*
            tag => return Err($crate::CodecError::InvalidTag($name, tag,)), })""",
    )
    contains("u32 kind field", f, "U32: u32 => u32 / u32,")
    imacro = f.split("macro_rules! integer_fields {", 1)[1].split(
        "integer_fields! {", 1
    )[0]
    same(
        "u32 kind field write",
        body(imacro, "write", "            "),
        "writer.$write(*value); Ok(())",
    )
    same("u32 kind field read", body(imacro, "read", "            "), "reader.$read()")


def envelope(e):
    contains(
        "header bytes",
        e,
        r'const MAGIC: &[u8; 8] = b"PSICORE\0"; const FORMAT_MARKER: u16 = 5;',
    )
    same(
        "root table initialization",
        body(e, "new", "        ", selector=r"\(arena: &'arena TermArena"),
        """
        Self { arena, nodes, by_handle: HashMap::new(), by_bytes: HashMap::new(), count: 0, }""",
    )
    same(
        "certificate writer",
        body(e, "encode_mathematical_certificate"),
        """
        let mut writer = Writer::default();
        let mut term_writer = MathematicalTermWriter::new(arena, writer.nested());
        for declaration in &certificate.signature {
            term_writer.encode_term(declaration.ty)?;
            if let Some(body) = declaration.body { term_writer.encode_term(body)?; }
        }
        for &binding in &certificate.context { term_writer.encode_term(binding)?; }
        term_writer.encode_term(certificate.term)?; term_writer.encode_term(certificate.expected)?;
        let MathematicalTermWriter { nodes, by_handle, count, .. } = term_writer;
        writer.bytes(MAGIC); writer.u16(FORMAT_MARKER); writer.u32(certificate.level_arity);
        writer.u32(count); writer.bytes(&nodes.finish());
        writer.len("mathematical certificate signature", certificate.signature.len(), )?;
        for declaration in &certificate.signature {
            writer.u32(declaration.level_arity); writer.u32(by_handle[&declaration.ty]);
            writer.boolean(declaration.body.is_some());
            if let Some(body) = declaration.body { writer.u32(by_handle[&body]); }
            DeclKind::write(&mut writer, &declaration.kind)?;
        }
        writer.len("mathematical certificate context", certificate.context.len(), )?;
        for &binding in &certificate.context { writer.u32(by_handle[&binding]); }
        writer.u32(by_handle[&certificate.term]); writer.u32(by_handle[&certificate.expected]);
        Ok(writer.finish())""",
    )
    same(
        "certificate reader",
        body(e, "decode_mathematical_certificate"),
        """
        decode_canonical(bytes, |reader| {
            if reader.take(MAGIC.len())? != MAGIC { return Err(CodecError::InvalidMagic); }
            let format_marker = reader.u16()?;
            if format_marker != FORMAT_MARKER { return Err(CodecError::UnsupportedFormatMarker(format_marker)); }
            let level_arity = reader.u32()?; let node_count = bounded_count(reader, 1)?;
            let mut arena = TermArena::new(); let mut handles = Vec::with_capacity(node_count);
            for _ in 0..node_count { let term = decode_term(reader, &handles)?; handles.push(arena.insert(term)); }
            let signature_count = bounded_count(reader, 1)?; let mut signature = Vec::with_capacity(signature_count);
            for _ in 0..signature_count { signature.push(Declaration {
                level_arity: reader.u32()?, ty: decode_root(reader, &handles)?,
                body: if reader.boolean()? {Some(decode_root(reader, &handles)?)} else {None},
                kind: DeclKind::read(reader)?, }); }
            let context_count = bounded_count(reader, 1)?; let mut context = Vec::with_capacity(context_count);
            for _ in 0..context_count { context.push(decode_root(reader, &handles)?); }
            let term = decode_root(reader, &handles)?; let expected = decode_root(reader, &handles)?;
            Ok(DecodedMathematicalCertificate {arena,certificate: MathematicalCertificate {
                signature,level_arity,context,term,expected,},})
        }, |decoded| encode_mathematical_certificate(&decoded.arena, &decoded.certificate), )""",
    )
    same(
        "root indexing",
        body(e, "decode_root"),
        """
        let index = usize::try_from(reader.u32()?).map_err(|_| CodecError::MalformedMathematicalCertificate("root index too large"))?;
        handles.get(index).copied().ok_or(CodecError::MalformedMathematicalCertificate("root index outside the term table",))""",
    )


def audit(sources):
    primitives(sources["wire"])
    kinds(sources["fields"], sources["envelope"])
    envelope(sources["envelope"])


def reviewed_sources(compiler):
    compiler = Path(compiler)

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    pin = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != pin:
        raise ValueError("Omega checkout differs from certificate framing pin")
    sources = {}
    for name, (relative, blob) in BLOBS.items():
        path = ARTIFACT + relative
        if (
            git("rev-parse", pin + ":" + path) != blob
            or git("hash-object", "--path", path, path) != blob
        ):
            raise ValueError(f"Unreviewed certificate framing source: {path}")
        sources[name] = (compiler / path).read_text(encoding="utf-8")
    return sources


def check_source(compiler):
    sources = reviewed_sources(compiler)
    audit(sources)
    controls = [
        (
            "big-endian word",
            "wire",
            "pub fn u32(&mut self, value: u32) {\n        self.bytes(&value.to_le_bytes());",
            "pub fn u32(&mut self, value: u32) {\n        self.bytes(&value.to_be_bytes());",
            "writer u32",
        ),
        (
            "wrong boolean value",
            "wire",
            "1 => Ok(true),\n            value => Err(CodecError::InvalidBoolean(value)),",
            "1 => Ok(false),\n            value => Err(CodecError::InvalidBoolean(value)),",
            "reader boolean",
        ),
        (
            "swapped inductive kind fields",
            "envelope",
            "num_mutual: U32, mutual_index: U32",
            "mutual_index: U32, num_mutual: U32",
            "kind field table",
        ),
        (
            "wide kind tag",
            "fields",
            "writer.u8($tag);",
            "writer.u32($tag);",
            "kind tag and payload write",
        ),
        (
            "wide kind read",
            "fields",
            "Ok(match reader.u8()? {\n                    $($tag => $ty::$variant",
            "Ok(match reader.u32()? {\n                    $($tag => $ty::$variant",
            "kind tag and payload read",
        ),
        (
            "omitted body root traversal",
            "envelope",
            "term_writer.encode_term(body)?;",
            "",
            "certificate writer",
        ),
        (
            "omitted body root word",
            "envelope",
            "writer.u32(by_handle[&body]);",
            "",
            "certificate writer",
        ),
        (
            "swapped final roots",
            "envelope",
            "writer.u32(by_handle[&certificate.term]);\n        writer.u32(by_handle[&certificate.expected]);",
            "writer.u32(by_handle[&certificate.expected]);\n        writer.u32(by_handle[&certificate.term]);",
            "certificate writer",
        ),
        (
            "context filled with term",
            "envelope",
            "writer.u32(by_handle[&binding]);",
            "writer.u32(by_handle[&certificate.term]);",
            "certificate writer",
        ),
        (
            "read body but drop it",
            "envelope",
            "Some(decode_root(reader, &handles)?)",
            "{decode_root(reader, &handles)?; None}",
            "certificate reader",
        ),
        (
            "swapped decoded final roots",
            "envelope",
            "let term = decode_root(reader, &handles)?;\n                let expected = decode_root(reader, &handles)?;",
            "let expected = decode_root(reader, &handles)?;\n                let term = decode_root(reader, &handles)?;",
            "certificate reader",
        ),
        (
            "ignored trailing bytes",
            "wire",
            "if reader.remaining() != 0 {\n        return Err(CodecError::TrailingBytes(reader.remaining()));",
            "if false {\n        return Err(CodecError::TrailingBytes(reader.remaining()));",
            "canonical read",
        ),
    ]
    for name, key, before, after, label in controls:
        original = sources[key]
        if original.count(before) != 1:
            raise ValueError(
                f"Expected one mutation site for {name}; got {original.count(before)}"
            )
        mutated = dict(sources)
        mutated[key] = original.replace(before, after)
        try:
            audit(mutated)
        except ValueError as err:
            if str(err) != label + " differs from the certificate framing contract":
                raise
        else:
            raise AssertionError(f"Rust framing audit accepted {name}")
    print(
        f"Certificate framing matched three pinned Rust files and rejected {len(controls)} source mutations.",
        flush=True,
    )
