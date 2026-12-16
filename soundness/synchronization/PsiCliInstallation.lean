import PsiArgumentInstallation
import PsiCliWire

namespace Omega.Synchronization.Compiler.CliInstallation
open ArgumentInstallation (Inputs Stamp once source stamp)

-- Share the existing application, SDK Build and installer review with
-- ProcessArguments. This extension cannot approve a different SDK.
def additional : List Stamp := [
  ("source/library/system/stderr.omg",
    39990,0xf91703af77b3c64bf78a4415edf25efe90dd84c34c7683463a006892230c0556),
  ("source-rust/subsystems/compiler/psi-to-code/targets/runtime-abi/src/descriptor_io.rs",
    12254,0x13d165dfc0ab85158f1140cafb3fac54eba27c6dc52803b6a61d46856d1271bb),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/io/descriptor_io.rs",
    27487,0x6738afb90ef091621f7ec4b652ff49305154d213fe226315c274ab3bfc6c1a30),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/filesystem/linux.rs",
    29363,0xaef2ef8028e5efd02f682ef77a817ed4e8eb50bc8d650eeda11c4e276066d93d),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/io/buffered_output.rs",
    13582,0x1e5f0efa6dbbedd2232468ad5d34e8d41b730375d9f62f450e4c2fa1d3633f9d),
  ("source-rust/subsystems/compiler/psi-to-code/targets/target/src/linux_filesystem.rs",
    2540,0x2f9d21609f37a90daf3626e5fd7fd8fc9dc0b99cfb91d0d79ee682ec25ce0715)]

def bindings := r#"    Build::select_provider::<|stderr|::ErrorConsole, |stderr|::LinuxX86ErrorConsole>(builder, linux_x86_64);
    Build::bind_native::<|stderr|::LinuxX86ErrorIo::write>(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: 1 });
    Build::bind_native::<|stderr|::LinuxX86ErrorIo::write_slice>(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: 1 });"#

def selector := r#"        (TargetProfile::LinuxX64, 1) | (TargetProfile::LinuxArm64, 64) => {
            DescriptorOperation::Write
        }"#

def installation := r#"                if let Some(adapter) = descriptor_io::DescriptorIoImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    input.as_ref().cloned(),
                    output.clone(),
                    &context.filesystem,
                )? {
                    instance.bind_import(*slot, adapter)?;
                    installed.descriptors.push(*slot);
                    continue;
                }"#

def route := r#"                if let Some(filesystem) = &self.linux_filesystem
                    && !(matches!(*descriptor, 1 | 2) && filesystem.models_standard(*descriptor))
                {
                    let descriptor = i32::try_from(*descriptor).map_err(|_| invalid_operands())?;
                    return self.result(filesystem.write(descriptor, &bytes[..count])?);
                }
                self.output.append(*descriptor, &[&bytes[..count]])?;"#

-- These are source review tripwires. They establish neither Rust
-- semantics nor which host supplied the winning adapter. In particular,
-- the host must preserve descriptor 2 as the modeled standard stream.
def structural (shared extra : Inputs) : Bool := Id.run do
  let some app := source shared 0 | return false
  let some sdk := source shared 3 | return false
  let some installer := source shared 7 | return false
  let some err := source extra 0 | return false
  let some abi := source extra 1 | return false
  let some adapter := source extra 2 | return false
  let some fs := source extra 3 | return false
  let some out := source extra 4 | return false
  let some kernel := source extra 5 | return false
  return once app "use {system}/stderr.omg as err;" &&
    once app "|err|::ErrorConsole::write_line(\"omega --version takes no arguments\");" &&
    once sdk bindings && once installer installation && once abi selector &&
    once err "error_write_bytes::<LinuxX86ErrorBytes>(text, true);" &&
    once err "posix_error_write_byte::<LinuxX86ErrorRaw>(byte);" &&
    once err "let _written: i64 = Raw::write(2, @mutable cell, 1);" &&
    once err "LinuxX86ErrorIo::write(descriptor, buffer, count)" &&
    once adapter "runtime_abi::descriptor_system_call(system_call.target, system_call.number)" &&
    once adapter "super::super::admit_exact_foreign_call(&signature, declaration, binding, &native_signature)?;" &&
    once adapter route && once fs "self.context.linux.borrow().models_standard(descriptor)" &&
    once out "let mut err = std::io::stderr().lock();" &&
    once out "if self.writes_host_descriptor() {" &&
    !kernel.contains "(LinuxX64, 1)"

def check (cli : CliBuild.Inputs) (shared extra : Inputs) : Bool :=
  ArgumentInstallation.check cli shared && structural shared extra &&
    decide (extra.map stamp = additional)

theorem exact {cli shared extra} (ok : check cli shared extra = true) :
    ArgumentInstallation.check cli shared = true ∧ structural shared extra = true ∧
    extra.map stamp = additional ∧ ∀ k : CliWire.Kind,
      ("process_authority",k.service) ∈ CliBuild.reaches ∧
      ("process_authority",k.service) ∈ CliBuild.requests := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨valid,_⟩ := ArgumentInstallation.exact ok.1.1
  obtain ⟨_,_,_,_,_,_,subset,_⟩ := CliBuild.exact valid
  refine ⟨ok.1.1,ok.1.2,ok.2,?_⟩
  intro k
  have used : ("process_authority",k.service) ∈ CliBuild.reaches := by cases k <;> decide
  exact ⟨used, subset _ used⟩

theorem changed {cli shared extra other} (ok : check cli shared extra = true)
    (edit : extra.map stamp ≠ other.map stamp) : check cli shared other = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact edit ((exact ok).2.2.1.trans (exact accepted).2.2.1.symm)

def readFiles (root sdk : System.FilePath) (files : List Stamp) : IO Inputs := do
  files.mapM fun (name,_,_) => do
    let base := "source/library/"
    let path := if name.startsWith base then sdk / (name.drop base.length).toString else root / name
    unless (← path.symlinkMetadata).type == .file do
      throw (IO.userError s!"Expected regular provider input {name}")
    return (name,← IO.FS.readBinFile path)

def verify (root sdk : System.FilePath) : IO Unit := do
  let cli ← CliBuild.readProject (root / "source/application")
  let shared ← readFiles root sdk ArgumentInstallation.reviewed
  let extra ← readFiles root sdk additional
  unless check cli shared extra do
    throw (IO.userError "Unreviewed CLI, SDK or Linux host provider source")

#print axioms exact
#print axioms changed

end Omega.Synchronization.Compiler.CliInstallation
