"""Check the whole-table composition, its pinned Rust adapters and public codec examples."""

import hashlib
import os
import re
import shutil
import subprocess
from pathlib import Path

import verify
from soundness.key.check import WIRE, primitive_bodies
from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import term_layout
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
PSICORE = WIRE / "src/term_wire.rs"


def sections(compiler):
    wire = (compiler / PSICORE).read_text(encoding="utf-8")
    prim = (compiler / WIRE.parent / "declaration-encoding/src/wire.rs").read_text(
        encoding="utf-8"
    )
    arena = (compiler / "source-rust/foundation/arena/src/arena.rs").read_text(
        encoding="utf-8"
    )
    funcs = {}
    for name in ("encode_mathematical_certificate", "decode_mathematical_certificate"):
        funcs[name] = unique_match(
            wire, rf"^    pub fn {name}\(.*?\) -> Result<[^\n]+> (\{{.*?^    \}})"
        )
    funcs["writer initialization"] = unique_match(
        wire,
        r"fn new\(arena: &'arena TermArena, nodes: Writer\) -> Self (\{.*?^        \})",
    )
    funcs["visit/emit scheduler"] = unique_match(
        wire,
        r"fn encode_term\(&mut self, handle: TermHandle\) -> Result<u32, CodecError> (\{.*?^        \})",
    )
    funcs["byte interning"] = unique_match(
        wire,
        r"fn emit\(&mut self, handle: TermHandle\) -> Result<\(\), CodecError> (\{.*?^        \})",
    )
    funcs["canonical re-encoding gate"] = unique_match(
        prim, r"pub fn decode_canonical<T>\(.*?\) -> Result<T, CodecError> (\{.*?^\})"
    )
    funcs["one-based arena index"] = unique_match(
        arena, r"fn next_arena_index\(storage_len: usize\) -> u32 (\{.*?^\})"
    )
    for name in ("nested", "finish"):
        funcs["node buffer " + name] = unique_match(
            prim, rf"pub fn {name}\([^\n]*\) -> [^\n]+? (\{{.*?^    \}})"
        )
    return funcs


def fingerprint(src):
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


def check_children(expanded, compiler):
    _, layout = term_layout(compiler)
    body = unique_match(
        expanded,
        r"^        fn simple_children\(term: &Term\) -> Vec<TermHandle> (\{.*?^        \})",
    )
    # rustc expands each vec![fields...] into an allocation initialized with that ordered array.
    arm = re.compile(
        r"Term::(\w+)\s*\{\s*([\w,\s]+)\}\s*=>\s*::alloc::boxed::box_assume_init_into_vec_unsafe\(::alloc::intrinsics::write_box_via_move\(::alloc::boxed::Box::new_uninit\(\),\s*\[([\w,\s]+)\]\)\),"
    )
    children = {}
    for kind, bound, ordered in arm.findall(body):
        names = [x.strip() for x in ordered.split(",")]
        if kind in children or names != [x.strip() for x in bound.split(",")]:
            raise ValueError(f"Child array disagrees with fields in {kind}")
        children[kind] = names
    if (
        children != layout
        or "".join(arm.sub("", body).split()) != "{match*term{_=>Vec::new(),}}"
    ):
        raise ValueError(
            "The table writer's child arrays differ from the kernel's ordered fields"
        )


def root_model(compiler):
    primitive = (
        (HERE.parent / "key/rows.rs.in")
        .read_text(encoding="utf-8")
        .split("type TermHandle = usize;")[0]
    )
    for key, body in primitive_bodies(compiler).items():
        primitive = replace_once(primitive, "@@" + key + "@@", body)
    source = (compiler / PSICORE).read_text(encoding="utf-8")
    root = unique_match(
        source,
        r"^    fn decode_root\(.*?\) -> Result<TermHandle, CodecError> (\{.*?^    \})",
    )
    root = replace_once(
        root,
        "let index = usize::try_from",
        """broadcast use {vstd::seq::group_seq_axioms,vstd::seq_lib::group_seq_properties};
        proof {lemma_auto_spec_u32_to_from_le_bytes();}
        let ghost offset=reader.offset;
        proof {read_prefix(reader.bytes@,offset as int,le(index),suffix);}
        assert(reader.bytes@.subrange(offset as int,offset as int+4) =~= le(index));
        let index = usize::try_from""",
    )
    read_prefix = unique_match(
        (HERE.parent / "key_levels/rows.rs.in").read_text(encoding="utf-8"),
        r"^(proof fn read_prefix\(.*?^\})",
    )
    return (
        primitive
        + read_prefix
        + "\n"
        + replace_once(
            (HERE / "root.rs.in").read_text(encoding="utf-8"), "@@ROOT@@", root
        )
    )


def check(lean, verus, compiler, out):
    out.mkdir(parents=True, exist_ok=True)
    src = sections(compiler)
    if {name: fingerprint(body) for name, body in src.items()} != REVIEWED:
        raise ValueError(
            "Review the table scheduler, storage, root selections or canonical gate against Table.lean"
        )
    expanded = subprocess.check_output(
        ["mbx", "rustc", "-p", "terminal-wire", "--lib", "--", "-Zunpretty=expanded"],
        cwd=compiler,
        env=dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST),
        encoding="utf-8",
    )
    check_children(expanded, compiler)
    theorem = (HERE / "Table.lean").read_text(encoding="utf-8")
    report = verify.run(
        [
            lean,
            "-DwarningAsError=true",
            "-o",
            out.resolve() / "Table.olean",
            HERE / "Table.lean",
        ]
    )
    arena_report = verify.run(
        [lean, "-DwarningAsError=true", HERE / "Arena.lean"],
        env=dict(os.environ, LEAN_PATH=str(out.resolve())),
    )
    (out / "arena.log").write_text(arena_report, encoding="utf-8")
    if (
        "'Omega.KeyTable.StoredArena.structural' depends on axioms: [propext, Classical.choice, Quot.sound]"
        not in arena_report.splitlines()
    ):
        raise ValueError(f"Unexpected structural arena axioms: {arena_report}")
    (out / "table.log").write_text(report, encoding="utf-8")
    for name in ["room_for_new_row", "roots_roundtrip"]:
        expected = f"'Omega.KeyTable.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in report.splitlines():
            raise ValueError(f"Unexpected theorem axioms for {name}: {report}")
    for name, before, after, target in MUTATIONS:
        target_line = theorem[: theorem.index(target)].count("\n") + 1
        source = out / (name + ".lean")
        source.write_text(replace_once(theorem, before, after), encoding="utf-8")
        rejected = verify.run([lean, "-DwarningAsError=true", source], expected=(1,))
        (out / (name + ".log")).write_text(rejected, encoding="utf-8")
        # The mutation changes only an executable expression. Its owning proof must fail.
        errors = [int(n) for n in re.findall(r":(\d+):\d+: error:", rejected)]
        end = theorem.index("\n\n", theorem.index(":= by", theorem.index(target)))
        end_line = theorem[:end].count("\n") + 1
        if not any(target_line <= n <= end_line for n in errors):
            raise ValueError(f"{name} must fail its {target} proof, got {rejected}")
    model = root_model(compiler)
    verify_case(verus, out, "root_index", model)
    verify_case(
        verus,
        out,
        "always_first_root",
        replace_once(model, ".get(index)", ".get(0)"),
        "postcondition not satisfied",
    )
    sandbox = out / "example"
    sandbox.mkdir(exist_ok=True)
    source_dir = verify.ROOT / "receiver"
    manifest = (
        (source_dir / "Cargo.toml")
        .read_text(encoding="utf-8")
        .replace("../.omega/", compiler.resolve().as_posix() + "/")
    )
    (sandbox / "Cargo.toml").write_text(
        manifest + '\n[[example]]\nname="key_table"\npath="roundtrip.rs"\n',
        encoding="utf-8",
    )
    shutil.copyfile(source_dir / "Cargo.lock", sandbox / "Cargo.lock")
    shutil.copyfile(HERE / "roundtrip.rs", sandbox / "roundtrip.rs")
    public = verify.run(
        [
            "mbx",
            "run",
            "--quiet",
            "--locked",
            "--manifest-path",
            sandbox.resolve() / "Cargo.toml",
            "--target-dir",
            source_dir / "target",
            "--example",
            "key_table",
        ],
        cwd=compiler,
    )
    (out / "public-codec.log").write_text(public, encoding="utf-8")
    if (
        "12 allocation and sharing variants preserved all 9 ordered roots in 5 distinct rows; the invalid root was refused"
        not in public
    ):
        raise ValueError(public)


MUTATIONS = [
    (
        "alias_to_first",
        "byHandle := update s.byHandle h i}, i)",
        "byHandle := update s.byHandle h 0}, i)",
        "theorem intern_correct",
    ),
    (
        "emit_before_children",
        "(get h).children.map Step.visit ++ .emit h :: todo",
        ".emit h :: (get h).children.map Step.visit ++ todo",
        "theorem visit_completes",
    ),
    (
        "reverse_receiver_table",
        "return ⟨arena,s.handles ++ [handle],tail⟩",
        "return ⟨arena,handle :: s.handles,tail⟩",
        "theorem one_row",
    ),
    (
        "skip_first_row",
        "| n+1, s => (readOne pr api s).bind (readTable pr api n)",
        "| n+1, s => readTable pr api n s",
        "theorem readTable_snoc",
    ),
]

REVIEWED = {
    "encode_mathematical_certificate": "cfefde8c69b7d17105a7bc0eb39d5e8621f1c9377047cb0757c56b1c9180034e",
    "decode_mathematical_certificate": "af1013385762ce8814e88fa71fcd24aa867c9ee5a9a0825b8b5afab18434206f",
    "writer initialization": "0f3fc35126a229ce532d79a06b8bf46800c3ea894c2148cce165c34621fff7d5",
    "visit/emit scheduler": "e58bcad4bb83953bcc77d3f5a4d3367839915943f7dc50c8328bae52281aeff9",
    "byte interning": "b9c747a6b9872ecfcd56b339f1e6ce65fd41698bad4f1061d4b6c57c269c59c9",
    "canonical re-encoding gate": "ac546793e6438be728dbf57239663bae0ef4e2ebb0f3ee075ed714cf1c937ed0",
    "one-based arena index": "861ed446f6c761a682718749476dc1819ed7186a7307b46de694297855129cd9",
    "node buffer nested": "d05a898a2787bb868e3476f1780c03e50e1cfb64af504739cba7718af9bf425a",
    "node buffer finish": "99abcf801d7f701ee587f8315744b9051279a55e9f3b13137b8567c0d122f8a2",
}
