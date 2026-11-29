"""Verify the pinned inference cache's scope interning and cache protocol."""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from soundness.verus_run import verify_case

TYPING = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/typing.rs"
BLOB = "99ef6a0c808e3b5e069b835c683835b50e700ef7"
VERSION = "0.2026.11.22.1ce6a59"


def replace(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return text.replace(before, after)


def one(text, pattern):
    found = re.findall(pattern, text, re.DOTALL | re.MULTILINE)
    if len(found) != 1:
        raise ValueError(f"Expected one occurrence of {pattern!r}, got {len(found)}")
    return found[0]


def driver_body(text, name):
    return one(
        text,
        r"    (?:pub\(crate\) )?fn "
        + name
        + r"(?:<'a>)?\(.*?\) -> Result<[^\n]+> (\{.*?^    \})",
    )


def checked_body(actual, expected, name):
    def tokens(source):
        return re.findall(r"\w+|[^\w\s]", re.sub(r"//[^\n]*", "", source))

    if tokens(actual) != tokens(expected):
        raise ValueError(f"Unreviewed {name} driver")


def certificate_driver(text):
    checked_body(
        driver_body(text, "check_certificate_context"),
        """{
            let mut inferred = InferredTypes::under(&context);
            for &binding in bindings {
                let ty = drive_in_context(arena, &context, Operation::Infer(binding), budget, &mut inferred,)?
                    .require_inferred();
                inferred_sort(arena, &context, binding, ty, budget)?;
                context.bindings.push(binding);
            }
            drive_in_context(arena, &context, Operation::Check { term, expected }, budget, &mut inferred,)
                .map(JudgmentValue::require_checked)
        }""",
        "certificate context",
    )


def generate(text):
    one(
        text,
        r"#\[derive\(Default\)\]\s*struct InferredTypes \{\s*initial_bindings: usize,\s*scopes: HashMap<\(InferenceScope, TermHandle\), InferenceScope>,\s*active_bindings: Vec<\(TermHandle, InferenceScope\)>,\s*types: HashMap<\(InferenceScope, TermHandle\), TermHandle>,\s*\}",
    )
    under = one(
        text,
        r"fn under\(context: &Context\) -> Self \{\s*Self \{\s*initial_bindings: (.*?),\s*\.\.Self::default\(\)",
    )
    under = (
        replace(under, "context.len()", "context.bindings.len()")
        if under == "context.len()"
        else under
    )
    one(text, r"pub fn len\(&self\) -> usize \{\s*self.bindings.len\(\)\s*\}")
    checked_body(
        driver_body(text, "drive"),
        "{ drive_in_context(arena, context, operation, budget, &mut InferredTypes::under(context),) }",
        "ordinary",
    )
    certificate_driver(text)
    drive = driver_body(text, "drive_in_context")
    one(
        drive,
        r"^\{\s*let mut context = context.clone\(\);\s*let mut pending = Vec::new\(\);\s*let mut current = operation;\s*loop",
    )
    one(text, r"Operation::ReusedInference\(ty\) => JudgmentValue::Inferred\(ty\)")
    body = one(
        text,
        r"fn scope\(&mut self, context: &Context\) -> InferenceScope \{(.*?)^        \}",
    )
    original_offset = one(body, r"let bindings = &context.bindings\[(.*?)\.\.\];")
    offset = original_offset.replace(
        "self.initial_bindings", "initial_bindings"
    )
    comparison = one(text, r"    mod comparison \{(.*?)^    \}")
    # Inventory the mutable binder accesses across the driver and the two
    # comparison routines receiving its mutable context.
    operations = re.findall(
        r"context\.bindings\.([a-z_]+\([^)]*\))", drive + comparison
    )
    if sorted(set(operations)) != ["len()", "push(domain)", "truncate(prefix)"]:
        raise ValueError(f"Unreviewed context access: {sorted(set(operations))}")
    saves = re.findall(r"(?:let prefix = |prefix: )(context\.bindings\.\w+\(\))", drive)
    if len(saves) != 7 or len(set(saves)) != 1:
        raise ValueError("Unreviewed origin of a restoration prefix")
    if (
        drive.count("&mut context") != 1
        or "work.resume(arena, &mut context, value, budget)?" not in drive
    ):
        raise ValueError("Unreviewed mutable context borrow")
    if re.search(
        r"context\.(?:signature|level_arity)\s*=|\*context\s*=|context\.bindings\s*=",
        drive + comparison,
    ):
        raise ValueError("Unreviewed replacement of the drive context")
    common, bump = one(
        body, r"(let mut common = 0;\s*while .*?)\s*\{\s*(common \+= 1;)\s*\}"
    )
    truncate, last = one(
        body, r"(self.active_bindings.truncate\([^)]*\);)\s*(let mut scope = .*?;)"
    )
    original_last = last
    last = replace(last, "InferenceScope(0)", "0")
    # The option combinator is expanded so Verus can see the last frame.
    last = replace(
        last,
        ".last()\n                .map_or(0, |&(_, scope)| scope)",
        ".last() { Some(item)=>item.1, None=>0 }",
    )
    last = replace(last, "let mut scope = self", "let mut scope = match self")
    iterator, intern, push, end = one(
        body,
        r"(for &binding in &bindings\[common\.\.\]) \{\s*(let next = .*?;\s*scope = .*?;)\s*(self.active_bindings.push\(.*?\);)\s*\}\s*(scope)\s*$",
    )
    # Every executable token in this method must belong to a projected
    # operation. A map mutation between two recognized statements would
    # otherwise disappear when the extracted loop is assembled.
    checked_body(
        body,
        f"let bindings = &context.bindings[{original_offset}..]; "
        f"{common} {{ {bump} }} {truncate} {original_last} "
        f"{iterator} {{ {intern} {push} }} {end}",
        "scope",
    )
    intern = re.sub(r"InferenceScope\((self.scopes.len\(\) \+ [01])\)", r"\1", intern)
    intern = replace(
        intern, "scope = *self.scopes.entry(", "let result = self.scopes.or_insert("
    )
    intern = replace(intern, ").or_insert(next)", ",next)")
    lookup = one(
        text,
        r"let mut current = operation;\s*loop \{\s*(if let Operation::\w+\(term\).*?^            \})\s*let mut value = match current",
    )
    lookup = replace(lookup, " = &current", " = op")
    lookup = replace(lookup, "let term = *term;", "")
    lookup = replace(lookup, "arena.required_bindings", "required_bindings")
    lookup = replace(lookup, "InferenceScope(0)", "0")
    lookup = replace(
        lookup, "inferred_types.scope(&context)", "interner.scope(bindings)"
    )
    lookup = replace(
        lookup,
        "if let Some(&ty) = inferred_types.types.get(&",
        "if let Some(ty) = types.get(",
    )
    lookup = replace(
        lookup,
        "current = Operation::ReusedInference(ty);",
        "return Action::ReusedInference(ty);",
    )
    frame = one(lookup, r"pending.push\(Pending::RememberInference \{(.*?)\}\);")
    lookup = replace(
        lookup,
        "pending.push(Pending::RememberInference {" + frame + "});",
        "return Action::RememberInference {" + frame + "};",
    )
    lookup = replace(
        lookup,
        "if let Some(ty)",
        """
        proof {
            snapshot_exact(interner.scopes,interner.order@);
            assert forall|k:Key| #[trigger] types.entries@.contains_key(k) implies
                k.0<interner.paths@.len() && typed(w,interner.paths@[k.0 as int],k.1,types.entries@[k]) by {
                assert(k.0<original.len());
                assert(interner.paths@[k.0 as int]==original[k.0 as int]);
            }
        }
        if let Some(ty)""",
    )
    lookup += "\nAction::Other"
    lookup = replace(
        lookup,
        "return Action::ReusedInference(ty);",
        "proof {assert(correct_scope(term,scope,bindings@,interner.paths@));}\nreturn Action::ReusedInference(ty);",
    )
    remember = one(
        text,
        r"Some\(Pending::RememberInference \{ scope, term \}\) => \{(.*?)^                    \}",
    )
    remember = replace(remember, "let ty = value.require_inferred();", "")
    remember = replace(remember, "inferred_types.types.insert", "types.insert")
    remember = replace(remember, "value = JudgmentValue::Inferred(ty);", "ty")
    tags = {
        "COMMON_START": common,
        "BUMP": bump,
        "TRUNCATE": truncate,
        "LAST": last,
        "INSERT_EDGE": intern,
        "PUSH": push,
        "END": end,
        "LOOKUP": lookup,
        "REMEMBER": remember,
    }
    tags.update(
        INITIAL=under,
        SLICE=f"context.bindings.as_slice().split_at({offset}).1",
        SAVE=saves[0],
        EXTEND="context.bindings."
        + next(op for op in operations if op.startswith("push"))
        + ";",
        RESTORE="context.bindings."
        + next(op for op in operations if op.startswith("truncate"))
        + ";",
    )
    program = (HERE / "Cache.rs.in").read_text(encoding="utf-8")
    for key, code in tags.items():
        program = replace(program, "@@" + key + "@@", code)
    return program


def check(verus, compiler, out, lean=None):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if (
        git("rev-parse", "HEAD") != rev
        or git("rev-parse", rev + ":" + TYPING) != BLOB
        or git("hash-object", "--path", TYPING, TYPING) != BLOB
    ):
        raise ValueError("Unexpected Omega revision or typing.rs")
    if VERSION not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("Unexpected Verus version")
    text = (compiler / TYPING).read_text(encoding="utf-8")
    controls, audits = check_projection(verus, text, out)
    check_kernel_and_ground(compiler, out, lean, controls, audits)


def check_projection(verus, text, out):
    program = generate(text)
    verify_case(verus, out, "inference_cache", program)
    # Retain the entire path history and the reported count, but discard the
    # physical lookup map on return. The former path-only contract allows it.
    verify_case(
        verus,
        out,
        "lost_physical_edges",
        replace(program, "assert(!keeps_edges(before,lost))", "assert(keeps_edges(before,lost))"),
        "assertion failed",
        function="lost_mapping_changes_snapshot",
    )
    # Both mutations passed the previous lookup postconditions. The first
    # clears the last open path on a closed hit or miss. The second inserts
    # an unrelated edge although an open lookup at the root traverses none.
    closed = "let scope = if required_bindings(term) == Some(0) {"
    for label, before, after in (
        (
            "closed_lookup_clears_active_path",
            closed,
            closed + "\n                    interner.active_bindings.truncate(0);",
        ),
        (
            "open_lookup_creates_unused_edge",
            "interner.scope(bindings)",
            """{
                        if bindings.len()==0 && interner.scopes.count==0 {
                            interner.intern(0,term);
                        }
                        interner.scope(bindings)
                    }""",
        ),
    ):
        verify_case(
            verus, out, label, replace(program, before, after),
            "postcondition not satisfied", function="lookup",
        )
    controls = [
        (
            "wrong_initial_depth",
            "initial_bindings: context.len(),",
            "initial_bindings: 0,",
        ),
        (
            "include_initial_binders",
            "&context.bindings[self.initial_bindings..]",
            "&context.bindings[0..]",
        ),
        (
            "same_depth_siblings",
            "self.active_bindings[common].0 == bindings[common]",
            "self.active_bindings[common].0 == self.active_bindings[common].0",
        ),
        (
            "truncate_to_root",
            "self.active_bindings.truncate(common)",
            "self.active_bindings.truncate(0)",
        ),
        (
            "colliding_new_scope",
            "InferenceScope(self.scopes.len() + 1)",
            "InferenceScope(self.scopes.len() + 0)",
        ),
        ("ignore_parent", "entry((scope, binding))", "entry((0, binding))"),
        (
            "remember_wrong_binding",
            "active_bindings.push((binding, scope))",
            "active_bindings.push((0, scope))",
        ),
        (
            "known_open_as_closed",
            "required_bindings(term) == Some(0)",
            "required_bindings(term).is_some()",
        ),
        (
            "unknown_as_closed",
            "required_bindings(term) == Some(0)",
            "required_bindings(term).is_none()",
        ),
        (
            "wrong_operation",
            "if let Operation::Infer(term) = &current",
            "if let Operation::ReusedInference(term) = &current",
        ),
        (
            "suspend_wrong_scope",
            "pending.push(Pending::RememberInference { scope, term });",
            "pending.push(Pending::RememberInference { scope: 0, term });",
        ),
        ("lookup_root_for_open", "types.get(&(scope, term))", "types.get(&(0, term))"),
        ("lookup_wrong_term", "types.get(&(scope, term))", "types.get(&(scope, 0))"),
        (
            "insert_wrong_scope",
            "types.insert((scope, term), ty)",
            "types.insert((0, term), ty)",
        ),
        (
            "insert_wrong_term",
            "types.insert((scope, term), ty)",
            "types.insert((scope, 0), ty)",
        ),
        (
            "insert_wrong_type",
            "types.insert((scope, term), ty)",
            "types.insert((scope, term), term)",
        ),
    ]
    diagnostics = {
        "colliding_new_scope": "assertion failed",
        "same_depth_siblings": "invariant not satisfied at end of loop body",
        "include_initial_binders": "assertion failed",
        "remember_wrong_binding": "assertion failed",
        "truncate_to_root": "assertion failed",
    }
    for label, before, after in controls:
        verify_case(
            verus,
            out,
            label,
            generate(replace(text, before, after)),
            diagnostics.get(label, "postcondition not satisfied"),
        )
    audits = [
        (
            "erase_edges_between_loops",
            "self.active_bindings.truncate(common);",
            "self.scopes.clear();\n            self.active_bindings.truncate(common);",
            "Unreviewed scope driver",
        ),
        (
            "share_cache_across_ordinary_queries",
            "&mut InferredTypes::under(context),",
            "&mut shared_cache,",
            "Unreviewed ordinary driver",
        ),
        (
            "discard_certificate_binding",
            "context.bindings.push(binding);",
            "context.bindings.clear();",
            "Unreviewed certificate context driver",
        ),
        (
            "reuse_cache_from_another_certificate",
            "let mut inferred = InferredTypes::under(&context);\n        for &binding in bindings {",
            "let mut inferred = shared_cache;\n        for &binding in bindings {",
            "Unreviewed certificate context driver",
        ),
        (
            "replace_signature",
            "let mut value = match current {",
            "context.signature = Signature::new();\n            let mut value = match current {",
            "Unreviewed replacement",
        ),
        (
            "restore_below_base",
            "Some(Pending::ConversionScope { prefix }) => {\n                        let equal = value.require_converted();\n                        context.bindings.truncate(prefix);",
            "Some(Pending::ConversionScope { prefix }) => {\n                        let equal = value.require_converted();\n                        context.bindings.truncate(0);",
            "Unreviewed context access",
        ),
    ]
    for label, before, after, diagnostic in audits:
        try:
            generate(replace(text, before, after))
        except ValueError as err:
            if diagnostic not in str(err):
                raise
            (out / (label + ".log")).write_text(str(err), encoding="utf-8")
        else:
            raise RuntimeError(f"Source audit accepted {label}")
    return 3 + len(controls), len(audits)


def check_kernel_and_ground(compiler, out, lean, controls, audits):
    cases = [
        (
            ["--test", "certificate_strict"],
            "a_certificate_binding_is_checked_under_its_own_prefix",
        ),
        (["--lib"], "only_binders_introduced_during_inference_receive_scope_keys"),
        (["--lib"], "shared_variables_keep_their_exact_binding_scope"),
        (["--lib"], "failed_inference_and_checking_do_not_supply_reusable_success"),
        (
            ["--lib"],
            "public_retaining_conversion_checks_operands_and_keeps_opaque_heads",
        ),
    ]
    for target, name in cases:
        proc = subprocess.run(
            ["mbx", "test", "--locked", "-p", "mathematical-kernel", *target, name],
            cwd=compiler,
            check=False,
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
        )
        report = proc.stdout + proc.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            proc.returncode
            or not re.search(
                rf"^test (?:[\w:]+::)?{re.escape(name)} \.\.\. ok$",
                report,
                re.MULTILINE,
            )
            or "1 passed; 0 failed" not in report
        ):
            raise RuntimeError(report)
    lean = lean or os.getenv("LEAN") or shutil.which("lean")
    if not lean:
        raise ValueError("Set LEAN to the repository's pinned Lean executable.")
    import verify

    version = subprocess.check_output([lean, "--version"], text=True)
    if verify.LEAN_COMMIT not in version:
        raise ValueError("Unexpected Lean revision")
    core = ROOT / "soundness/dependent/Dependent.lean"
    proof = HERE / "Ground.lean"
    env = dict(os.environ, LEAN_PATH=str(out.resolve()))
    for name, cmd, cwd in [
        (
            "core",
            [
                lean,
                "-DwarningAsError=true",
                "-o",
                out.resolve() / "Dependent.olean",
                core.name,
            ],
            core.parent,
        ),
        ("ground", [lean, "-DwarningAsError=true", proof.name], proof.parent),
    ]:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            check=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        report = proc.stdout + proc.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if proc.returncode:
            raise RuntimeError(report)
    for theorem in ["ground_weakening", "ground_independent_of_renaming"]:
        if (
            f"'Omega.Dependent.{theorem}' depends on axioms: [propext, Quot.sound]"
            not in report
        ):
            raise ValueError(f"Unexpected dependencies for {theorem}: {report}")
    print(
        f"Inference cache passed Verus, {controls} proof controls, {audits} source audit controls, {len(cases)} kernel tests and Lean ground weakening. Evidence: {out}",
        flush=True,
    )


if __name__ == "__main__":
    exe = ROOT / "soundness/levels/target/verus-release/verus-x86-win/verus.exe"
    check(
        os.getenv("VERUS") or (str(exe) if exe.exists() else "verus"),
        ROOT / ".omega",
        ROOT / ".out/inference-cache",
    )
