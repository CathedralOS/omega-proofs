"""Verify the Omega universe normalizer under two explicitly scoped map contracts."""

import argparse
import subprocess
from pathlib import Path

if __package__:
    from . import check_rust as rust
else:
    import check_rust as rust


def annotated():
    source = rust.reviewed_source(rust.ROOT / ".omega")
    base = (rust.HERE / "obligations.rs.in").read_text(encoding="utf-8")
    body = rust.unique_match(source, r"    fn normal_form\(root: &Level\) -> NormalLevel (\{.*?^    \})")
    record = rust.unique_match(body, r"(form\.offsets\s*\.entry\(\*index\).*?\.or_insert\(offset\);)")
    dominant = rust.unique_match(body, r"if (form\s*\.offsets\s*\.values\(\).*?\.is_some_and\([^\n]+\))")
    body = rust.replace_once(body, record, """proof { merged_under(form.offsets@, *index, offset, p, b); }
                    record_offset(&mut form, index, offset);""")
    body = rust.replace_once(body, dominant, "has_dominating_offset(&form)")
    body = rust.replace_once(body, "loop {", """loop
            invariant
                (form_under(&form, p, b) && task_under(current, p, b) && stack_under(pending@, p, b))
                    == (denotation(root, p) <= b),
                task_under(current, zero(), u64::MAX as nat),
                stack_under(pending@, zero(), u64::MAX as nat),
            ensures form_under(&form, p, b) == (denotation(root, p) <= b),
            decreases nodes(current.0) + stack_nodes(pending@),
        {""")
    body = rust.replace_once(body, "pending.push((right, offset));", """let ghost prior = pending@;
                    pending.push((right, offset));
                    assert(pending@.drop_last() == prior);""")
    body = rust.replace_once(body, "match pending.pop() {", """let ghost before_pop = pending@;
            match pending.pop() {""")
    body = rust.replace_once(body, "Some(next) => current = next,", """Some(next) => {
                    assert(pending@ == before_pop.drop_last());
                    current = next;
                },""")
    body = rust.replace_once(body, "form.constant = 0;", """proof {
                let i = choose|i: u32| form.offsets@.contains_key(i) && #[trigger] form.offsets@[i] >= form.constant;
                if under(form.offsets@, p, b) { assert(p(i) + form.offsets@[i] <= b); }
            }
            form.constant = 0;""")
    template = (rust.HERE / "normalizer.rs.in").read_text(encoding="utf-8")
    for token, text in {
        "LEVEL": rust.unique_match(source, r"^(pub enum Level \{.*?^\})"),
        "NORMAL_LEVEL": rust.unique_match(source, r"^    (struct NormalLevel \{.*?^    \})"),
        "DENOTATION": rust.unique_match(base, r"(pub open spec fn denotation\(.*?pub open spec fn nat_max[^\n]+)"),
        "MAP_RECORD": record,
        "MAP_DOMINANCE": dominant,
        "BODY": body,
    }.items():
        template = rust.replace_once(template, "@@" + token + "@@", text)
    if "@@" in template:
        raise ValueError("a template placeholder remains")
    return template


def check(verus, out):
    version = subprocess.check_output([verus, "--version"], encoding="utf-8")
    if f"Version: {rust.VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {rust.VERUS}, got {version}")
    out.mkdir(parents=True, exist_ok=True)
    source = annotated()

    def run(name, code, expected_error=None):
        file = out / (name + ".rs")
        file.write_text(code, encoding="utf-8")
        p = subprocess.run([verus, "--crate-type=lib", file], capture_output=True, text=True)
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        expected = "7 verified, 1 errors" if expected_error else "8 verified, 0 errors"
        if f"verification results:: {expected}" not in report.splitlines():
            raise RuntimeError(report)
        if expected_error and (p.returncode == 0 or expected_error not in report):
            raise RuntimeError(f"expected {expected_error} in {name}:\n{report}")
        if not expected_error and p.returncode:
            raise RuntimeError(report)
        print(f"{name}: {expected}", flush=True)

    run("normalizer", source)
    controls = [
        ("no_input_bound", "    requires denotation(root, zero()) <= u64::MAX,", "",
         "invariant not satisfied before loop"),
        ("lose_right_branch", "pending.push((right, offset));", "pending.push((left, offset));",
         "loop invariant not satisfied"),
        ("record_wrong_key", "old(form).offsets@.insert(*index,", "old(form).offsets@.insert(0,",
         "invariant not satisfied at end of loop body"),
        ("unjustified_absorption", "ensures yes ==> exists|i: u32|", "ensures true || exists|i: u32|",
         "postcondition not satisfied"),
        ("ignore_constant_floor", "forms.0.constant == forms.1.constant && forms.0.offsets@",
         "forms.0.offsets@", "postcondition not satisfied"),
    ]
    for name, old, new, error in controls:
        run(name, rust.replace_once(source, old, new), error)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--out", type=Path, default=rust.HERE / "target" / "verus-loop")
    args = parser.parse_args()
    check(args.verus, args.out)
