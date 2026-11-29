"""Read only the finite prefix grammar printed by the compiled Rust fixture."""

def read_tree(line):
    tokens = iter(line.split())

    def number():
        text = next(tokens)
        if not text.isascii() or not text.isdecimal() or int(text) >= 2**32:
            raise ValueError(f"Unexpected physical ordinal {text}")
        return text

    def level():
        op = next(tokens)
        if op in ("lit", "param"):
            return f"(.{op} {number()})"
        if op == "next":
            return f"(.next {level()})"
        if op == "join":
            return f"(.join {level()} {level()})"
        raise ValueError(f"Unexpected level {op}")

    def tree():
        op = next(tokens)
        if op in ("pi", "sigma"):
            return f"(branch .{op} {tree()} {tree()})"
        if op == "global":
            ordinal, count = number(), int(number())
            args = ", ".join(level() for _ in range(count))
            return f"(.leaf (.global {ordinal} [{args}]))"
        if op in ("strict", "relevant"):
            return f"(.leaf (.universe .{op} {level()}))"
        raise ValueError(f"Unexpected term {op}")

    result = tree()
    if next(tokens, None) is not None:
        raise ValueError(f"Trailing tokens in {line}")
    return result


def observation_source(template, output):
    values = {}
    fields = {"constant-query": "QUERY", "declared-type": "STORED", "inferred-type": "RESULT"}
    for line in output.splitlines():
        key, _, payload = line.partition(" ")
        if key in fields:
            if key in values:
                raise ValueError(f"Duplicate {key}")
            values[key] = read_tree(payload)
    if fields.keys() != values.keys():
        raise ValueError(f"Missing compiled observations: {output}")
    for key, value in values.items():
        template = template.replace(f"@@{fields[key]}@@", value)
    return template
