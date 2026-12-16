import PsiCliInstallation
import PsiPageInstallation
import PsiStorageProvider

namespace Omega.Synchronization.Compiler.StorageInstallation
open ArgumentInstallation (Inputs Stamp source stamp once)

-- Reviewed in addition to the shared CLI, stream and page installation.
-- The SDK root is selected independently of the repository root.
def additional : List Stamp := [
  ("source/application/project_build/staged_entry.omg",
    11360,0x062715b8422a2c0fc9ee0f8ee6955e50c4ded38d73089e139217c31b9c28534f),
  ("source/library/system/targets/linux_x86_64/posix_filesystem_native.omg",
    8050,0x31360136b2a222d793f9d6454055b65f4880fcce97bdcd52a73d8d4c20d03c47),
  ("source/library/system/bindings/filesystem_posix.omg",
    34340,0xe4dc69edd8827d7aeef64932ab908eb1203eb14c0ebe5cde68e9e52411374423),
  ("source-rust/subsystems/interpreter/embedding/instance/instance.rs",
    47082,0x2e28381b7c2f78062af622203ad5a610bfd0999901fe7071bc17c0e05d9fc974),
  ("source-rust/subsystems/interpreter/host/src/execution/serial.rs",
    24801,0xdf6dad53f3e1a9ff4ff58665cccdca1af51d2d581bfdffdcaf622fe2dcd45ea8),
  ("source-rust/subsystems/interpreter/instructions/calls/calls.rs",
    47919,0xe040d505b0943b940a31cb3aaab2b849a285bf7008364315decce017320722d8),
  ("source-rust/subsystems/interpreter/memory/providers/runs/empty_run.rs",
    79152,0x6e60b9699ffdeacab15b20dd075603089d010cf2f2243e976addfa40e8dd9124),
  ("source-rust/subsystems/compiler/psi/semantics/src/storage/activation/run_custody.rs",
    24186,0x7c84672da8c50667b0bb5721bc4844ce67c93f31bed8fbb02b2d670f3e3e5a0b),
  ("source/library/system/filesystem.omg",
    17973,0x33467f0b254ba147df2cf0323533e9fb3bd45533945134abb5580061f23de2c3),
  ("source/library/system/families/posix/filesystem_host.omg",
    13990,0x27fc93cb59cc6b859d2ff8254f9bc595923c65cb02947c61d7a68ca06601fd20),
  ("source/library/core/memory/run.omg",
    14069,0xe86116ce367fc2c7a43d14b3adcb3f687e0a33b6afba236369855b198fecffd9),
  ("source-rust/subsystems/interpreter/host/native-worker/src/host_filesystem/mapped.rs",
    27573,0x7a252aa2384fb7ba390c51371b18320fee2ded0946922092196cc37390effc40),
  ("source-rust/subsystems/interpreter/host/native-worker/src/private_filesystem/private_filesystem.rs",
    15324,0xf499d9c54922a78f49beae7656f1fd8519c80c8243cc1b37bf6fade54880fb42)]

private def syscall := r#"PosixFilesystemLinux::newfstatat>(builder, linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 262 })"#

private def binding := r#"                    descriptors,
                    filesystem::linux::LinuxFilesystemImport::admit("#

def structural (shared streams pages extra : Inputs) : Bool := Id.run do
  let some installer := source shared 7 | return false
  let some linux := source streams 3 | return false
  let some file := source pages 0 | return false
  let some entry := source extra 0 | return false
  let some api := source extra 1 | return false
  let some sdk := source extra 2 | return false
  let some selector := source streams 5 | return false
  let some embedding := source extra 3 | return false
  let some serial := source extra 4 | return false
  let some calls := source extra 5 | return false
  let some engine := source extra 6 | return false
  let some contracts := source extra 7 | return false
  return once entry "blocks? |fs|::Filesystem::symlink_metadata(path as + |paths|::Path)" &&
    once api "PosixFilesystemLinux::newfstatat(dirfd, path, buffer, flags)" &&
    once sdk syscall && once selector "(LinuxX64, 262) | (LinuxArm64, 79) => Self::Newfstatat," &&
    once installer binding &&
    once linux "LinuxFilesystemOperation::from_syscall(system_call.target, system_call.number)" &&
    once linux "Op::Newfstatat => (&[Dir, Path, Metadata, I32], STATUS, Status)," &&
    once linux "super::super::admit_exact_foreign_call(&signature, declaration, binding, &native)?;" &&
    once linux ".call(self.number, &mut kernel, result)" &&
    once linux "private.call(self.call.operation, &mut kernel)" &&
    once file "|run|::Run::initialize_zeroed_bytes::<u8 in Placement>(move extent)" &&
    once file "|run|::Run::retire_byte_run::<u8 in Placement>(move buffer.storage)" &&
    once file "|run|::Run::as_slice::<u8 in Placement, u8>(@old.storage)" &&
    once file "|run|::Run::as_mut_slice::<u8 in Placement, u8>(@mutable larger.storage)" &&
    once embedding "pub fn visit_synchronization_bindings(" &&
    once embedding "terminal_codec::visit_synchronization_rows_at(module, entry, |owner, row| {" &&
    once embedding "|| self.unbound_external_completions().next().is_some()" &&
    once serial "let entry = instance.visit_synchronization_bindings(" &&
    once serial "&adapters.synchronous," &&
    once embedding "std::ptr::addr_eq(installed, resolver)" &&
    once serial "!instance.uses_local_storage(boundary, adapters.storage())" &&
    once calls "self.byte_run(operation, byte_op, boundary_declaration, handler)?;" &&
    once calls "self.run_slice(operation, slice_op, boundary_declaration)?;" &&
    ["byte_run_initialize_contract","byte_run_retire_contract","run_slice_contract"].all
      (fun methodName => once contracts ("pub fn " ++ methodName) &&
        once engine ("terminal_semantics::" ++ methodName) && once embedding ("terminal_semantics::" ++ methodName))

def check (cli : CliBuild.Inputs) (shared streams pages extra : Inputs) : Bool :=
  CliInstallation.check cli shared streams && PageInstallation.check cli shared pages &&
    structural shared streams pages extra && decide (extra.map stamp = additional)

theorem exact {cli shared streams pages extra} (ok : check cli shared streams pages extra = true) :
    CliInstallation.check cli shared streams = true ∧
    PageInstallation.check cli shared pages = true ∧
    structural shared streams pages extra = true ∧ extra.map stamp = additional ∧
    ∀ s ∈ [("fsauth","FilesystemMetadataQuery"),("vm","OsPageMemory")],
      s ∈ CliBuild.reaches ∧ s ∈ CliBuild.requests := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨valid,_⟩ := ArgumentInstallation.exact (PageInstallation.exact ok.1.1.2).1
  obtain ⟨_,_,_,_,_,_,subset,_⟩ := CliBuild.exact valid
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2,?_⟩
  intro s mem
  have reaches : s ∈ CliBuild.reaches := by
    simp at mem
    rcases mem with rfl | rfl <;> decide
  exact ⟨reaches,subset _ reaches⟩

theorem changed {cli shared streams pages extra other}
    (ok : check cli shared streams pages extra = true) (edit : extra.map stamp ≠ other.map stamp) :
    check cli shared streams pages other = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact edit ((exact ok).2.2.2.1.trans (exact accepted).2.2.2.1.symm)

def verify (root sdk : System.FilePath) : IO Unit := do
  let cli ← CliBuild.readProject (root / "source/application")
  let shared ← CliInstallation.readFiles root sdk ArgumentInstallation.reviewed
  let streams ← CliInstallation.readFiles root sdk CliInstallation.additional
  let pages ← CliInstallation.readFiles root sdk PageInstallation.reviewed
  let extra ← CliInstallation.readFiles root sdk additional
  unless check cli shared streams pages extra do
    throw (IO.userError "Unreviewed CLI, SDK, storage resolver or Linux metadata adapter")

#print axioms exact
#print axioms changed

end Omega.Synchronization.Compiler.StorageInstallation
