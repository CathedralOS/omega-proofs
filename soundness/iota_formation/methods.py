"""Translate the pinned loop that builds a constructor method into pure application and Pi folds."""

import re
from pathlib import Path
from textwrap import indent

HERE = Path(__file__).resolve().parent


def arithmetic(source):
    tokens = re.findall(r"\w+(?:\.\w+)*|[-+()]", source)
    if "".join(tokens) != "".join(source.split()):
        raise ValueError(f"Unsupported arithmetic: {source}")
    it = iter(tokens)
    token = next(it, "")

    def advance():
        nonlocal token
        value, token = token, next(it, "")
        return value

    def atom():
        if token == "(":
            advance()
            value = expr()
            if advance() != ")":
                raise ValueError(source)
        else:
            value = (
                advance()
                .replace("target_inductive", "target")
                .replace("rec.", "entry.")
            )
            if not re.fullmatch(r"[\w.]+", value):
                raise ValueError(source)
        while token == "as":
            advance()
            cast = advance()
            if cast == "u32":
                value = f"(word ({value}))"
            elif cast != "usize":
                raise ValueError(cast)
        return value

    def expr():
        value = atom()
        while token in {"+", "-"}:
            op = advance()
            value = f"({value} {op} {atom()})"
        return value

    result = expr()
    if token:
        raise ValueError(source)
    return result


def rhs(s):
    for kind, fields, operation in (
        ("Apply", ("function", "argument"), "Raw.app"),
        ("Pi", ("domain", "codomain"), "Raw.pi"),
        ("Constant", ("declaration", "levels"), "Raw.global"),
    ):
        match = re.fullmatch(r"arena\.insert\(Term::" + kind + r" \{ (.+?) \}\)", s)
        if match:
            values = re.fullmatch(
                fields[0] + r": ([^,]+), " + fields[1] + r": ([^,]+),", match[1]
            )
            if not values:
                raise ValueError(s)
            return f"{operation} ({rhs(values[1])}) ({rhs(values[2])})"
    if match := re.fullmatch(r"arena\.insert\(Term::Variable\(\s*(.*?)\s*,?\s*\)\)", s):
        return "Raw.var (" + arithmetic(match[1]) + ")"
    if match := re.fullmatch(r"shift\(arena, (\w+), ([^,]+), ([^,]+)\)", s):
        return f"shift {match[1]} ({arithmetic(match[2])}) ({arithmetic(match[3])})"
    fixed = {
        "ctor.field_types.len()": "ctor.fields.length",
        "ctor.recursive_fields.len()": "ctor.recs.length",
        "rec.field_index": "entry.position",
        "rec.arg_binders.len()": "entry.binders.length",
        "id_levels.clone()": "levels",
    }
    return fixed[s] if s in fixed else arithmetic(s)


def iterator(s):
    if match := re.fullmatch(r"(\w+) in 0\.\.(\w+)", s):
        return match[1], f"List.range {match[2]}"
    if match := re.fullmatch(r"&(\w+) in &(ctor.output_indices|rec.index_args)", s):
        return match[1], {
            "ctor.output_indices": "ctor.outputs",
            "rec.index_args": "entry.indices",
        }[match[2]]
    match = re.fullmatch(
        r"\((\w+), (&?\w+)\) in ([\w.]+)\.iter\(\)\.enumerate\(\)(\.rev\(\))?", s
    )
    if not match:
        raise ValueError(f"Unsupported minor loop: {s}")
    ds = {
        "ctor.recursive_fields": "ctor.recs",
        "rec.arg_binders": "entry.binders",
        "ctor.field_types": "ctor.fields",
    }[match[3]]
    item = match[2].lstrip("&")
    return "(" + ("entry" if item == "rec" else item) + ", " + match[
        1
    ] + ")", ds + ".zipIdx" + (".reverse" if match[4] else "")


def project(src):
    body = src.split("for (c, ctor) in ctors.iter().enumerate() {")
    if len(body) != 2:
        raise ValueError("Missing unique minor builder")
    body = body[1].split("minor_tys.push(minor);", 1)[0]
    if not body or "fn " in body:
        raise ValueError("Missing end of minor builder")
    code = " ".join(re.sub(r"//[^\n]*", "", body).split())

    def parse():
        nonlocal code
        nodes = []
        while code and not code.startswith("}"):
            if code.startswith("for "):
                start, code = code[4:].split(" { ", 1)
                variable, values = iterator(start)
                child = parse()
                if not code.startswith("}"):
                    raise ValueError("Unclosed loop")
                code = code[1:].lstrip()
                nodes.append((variable, values, child))
            else:
                stmt, code = code.split(";", 1)
                code = code.lstrip()
                m = re.fullmatch(r"(let (?:mut )?)?(\w+) = (.*)", stmt)
                if not m:
                    raise ValueError(stmt)
                nodes.append((m[2], rhs(m[3]), bool(m[1])))
        return nodes

    def render(nodes, end):
        bindings = []
        for name, value, child in nodes:
            if isinstance(child, list):
                locals_ = {target for target, _, decl in child if decl is True}
                writes = {
                    target for target, _, decl in child if decl is False
                } - locals_
                if len(writes) != 1:
                    raise ValueError(
                        f"Expected a single loop accumulator, found {writes}"
                    )
                acc = writes.pop()
                bindings.append(
                    f"let {acc} := ({value}).foldl (fun {acc} {name} =>\n"
                    + indent(render(child, acc), "  ")
                    + f") {acc}"
                )
            else:
                bindings.append(f"let {name} := {value}")
        return "\n".join([*bindings, end])

    result = render(parse(), "minor")
    if code:
        raise ValueError(f"Unconsumed minor statements: {code}")
    return (
        (HERE / "Methods.lean.in")
        .read_text(encoding="utf-8")
        .replace("  @@GENERATED@@", indent(result, "  "))
    )
