import PsiStorageInstallation
import PsiRustCursor

namespace Omega.Synchronization.Compiler.CliInputs
open ArgumentInstallation

-- The four provider profiles stay at their original revisions. For the
-- hosted CLI update the ten changed files as a single ordered set. A
-- mixture of individually reviewed revisions is not a reviewed product.
def changed : List Stamp := [
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/host_imports.rs",
    44851,0xa100a69603fe667336539baeb44c10626bb6c051fe000cf6228762d0e40305fc),
  ("source/application/commands/compile/compile.omg",
    22572,0x7d2fbdcabf8d4a22b362a297fa628db922d71b77ac2c534a244e1804c8953fba),
  ("source/application/commands/inspect/inspect.omg",
    24171,0x22249a5b3f3fb0a1798e685c06c1b84ddde11481e93633322ef29a5cb806aaa7),
  ("source/application/commands/run/run.omg",
    40074,0xf401688c592aa51bfed0cf7dd20dee9866fb31a8d562f734a2ac5be8df7d9239),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/filesystem/linux.rs",
    29357,0xd5b39f0252cd5c2fc189d4209a251560e72efea159f8c364811c89d47e38b8dd),
  ("source/application/read_file.omg",
    7778,0xa849a6f1ac0c276dcda0770995ab395e14f5b166d0bc1351e322a3a52d29d59b),
  ("source-rust/subsystems/interpreter/embedding/instance/instance.rs",
    47420,0x0afb36a5cd352bbb94086b6c044602a32598d564167fa72db0d0c18d1f44660e),
  ("source-rust/subsystems/interpreter/host/src/execution/serial.rs",
    24807,0xc5ad20734d6a490eb479af61cd7879281f65b7e4b7690add991545d915c4eaaf),
  ("source-rust/subsystems/compiler/psi/semantics/src/storage/activation/run_custody.rs",
    24195,0x03cfd42dbcf7ccc7aa5e5f3112a92f36125359a911cabd4f90c53691fe649bd4),
  ("source-rust/subsystems/interpreter/host/native-worker/src/host_filesystem/mapped.rs",
    29536,0x2906938603897018064d24ff0ab4a9d1a7ae686d64dbd7902fc34998452bf971)]

def runtime : List Stamp := [
  ("source-rust/subsystems/interpreter/host/native-worker/src/host_filesystem/host_filesystem.rs",
    19838,0xad94d4a5c1759e47654432fe8f4c57f507c80139c4c4e96bba6b674f91fdc35e),
  ("source-rust/subsystems/interpreter/instructions/vm/control.rs",
    11905,0x8f456504c4db9d086042bd3bfc5bcf9703b98a8c0fbcc441b2932fad1bcdc4ca),
  ("source-rust/subsystems/interpreter/instructions/vm.rs",
    126845,0x5cc793650d6471a2befbe28f38beb966671ec66ab31ab57103cf3a7245c8c601),
  ("source-rust/subsystems/interpreter/instructions/execution/dispatch.rs",
    5525,0x2d04bb28e429049fb4a8ec7d89f15a8501f2f98b468a76039587e9ab16ed1c4f),
  ("source-rust/subsystems/interpreter/instructions/execution/cursor.rs",
    667,0x4297beeed1df6103171c972875a7843dce4819c49c917671efc799e4b7d200da),
  ("source-rust/subsystems/compiler/psi/artifact/codec/synchronization.rs",
    58948,0xd1c02503f261c9aba0065ca5687f3cedc89a688e598bc01b220aa9149a4ffc95),
  ("source-rust/subsystems/interpreter/embedding/program/execution.rs",
    47157,0xdd3dd05abd7fc70df983dfb31d7ba5e3f955400208926299ad6c3a1f84310c30)]

def update (files : List Stamp) := files.map fun (path,prev) =>
  (path,(changed.lookup path).getD prev)

structure Sources where
  arguments : Inputs
  streams : Inputs
  pages : Inputs
  storage : Inputs
  execution : Inputs

def expected : List Stamp :=
  update (ArgumentInstallation.reviewed ++ CliInstallation.additional ++
    PageInstallation.reviewed ++ StorageInstallation.additional) ++ runtime

def Sources.files (s : Sources) :=
  s.arguments ++ s.streams ++ s.pages ++ s.storage ++ s.execution

def Sources.selector (s : Sources) :=
  (s.execution[4]?.map Prod.snd).getD ByteArray.empty

-- These are source regression checks for the implementations being
-- modeled. Their presence is not a proof about Rust compilation.
def routes (s : Sources) : Bool := Id.run do
  let some fs := source s.execution 0 | return false
  let some lower := source s.execution 1 | return false
  let some vm := source s.execution 2 | return false
  let some fetch := source s.execution 3 | return false
  let some wire := source s.execution 5 | return false
  let some execution := source s.execution 6 | return false
  return once fs "self.descriptors[guest_index] = DescriptorSlot::Open(native);" &&
    once fs "self.modeled_standard[standard_index] = false;" &&
    once fs "self.descriptors[index] = DescriptorSlot::Uncertain;" &&
    once fs "Some(DescriptorSlot::Open(native)) => Ok(native.as_raw_fd())," &&
    once fs "Some(DescriptorSlot::Free) | None => Ok(-1)," &&
    once vm "machines: Vec<std::sync::OnceLock<Option<control::CheckedMachine>>>" &&
    once vm ".get_or_init(|| self.translate(program, idx))" &&
    once vm "control::CheckedMachine::check(&program.catalogs, idx, code)" &&
    once lower "|| source.entry != code.entry_block_id" &&
    once lower "|| source.blocks.len() != code.blocks.len()" &&
    once lower "if block.operations.len() != lowered.ops.len()" &&
    once lower ".all(|(op, fast)| operation(module, source, op, fast))" &&
    once lower "|| !terminator(source, block, &lowered.terminator)" &&
    once fetch "let translation = program.compiled_machine(index)?;" &&
    once fetch "let index = match cursor::position(" &&
    once fetch "cursor::Position::Invalid => return Err(malformed())," &&
    once fetch "let original = self.block.operations.get(index).ok_or(malformed())?;" &&
    once fetch "Some((_, block)) => Some(block.ops.get(index).ok_or(malformed())?)," &&
    once wire "Cleanup::InvokeOwned(_) => true," &&
    once wire "Cleanup::RetireHome(_) | Cleanup::DiscardRoot(_) | Cleanup::DiscardResidual(_) =>" &&
    once execution "self.check_synchronization_rows_with(entry, execution.float_evaluation)?;"

def check (s : Sources) : Bool :=
  ArgumentInstallation.structural s.arguments &&
  CliInstallation.structural s.arguments s.streams &&
  PageInstallation.structural s.arguments s.pages &&
  StorageInstallation.structural s.arguments s.streams s.pages s.storage &&
  routes s && RustCursor.check s.selector && decide (s.files.map stamp = expected)

theorem exact {s} (ok : check s = true) :
    ArgumentInstallation.structural s.arguments = true ∧
    CliInstallation.structural s.arguments s.streams = true ∧
    PageInstallation.structural s.arguments s.pages = true ∧
    StorageInstallation.structural s.arguments s.streams s.pages s.storage = true ∧
    routes s = true ∧ RustCursor.check s.selector = true ∧ s.files.map stamp = expected := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1.1,ok.1.1.1.1.1.2,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem mismatch {a b} (ok : check a = true) (diff : a.files.map stamp ≠ b.files.map stamp) :
    check b = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact diff ((exact ok).2.2.2.2.2.2.trans (exact h).2.2.2.2.2.2.symm)

def read (root : System.FilePath) : IO Sources := do
  let load := CliInstallation.readFiles root (root / "source/library")
  return ⟨← load ArgumentInstallation.reviewed,← load CliInstallation.additional,
    ← load PageInstallation.reviewed,← load StorageInstallation.additional,← load runtime⟩

#print axioms exact
#print axioms mismatch
end Omega.Synchronization.Compiler.CliInputs
