import PsiArgumentSerial
import PsiSourceDigest
import PsiCliBuild

namespace Omega.Synchronization.Compiler.ArgumentInstallation

-- Source review for the owned Linux x86-64 argument adapter. No evidence
-- from a retained image can name a winning adapter or grant it authority.
abbrev Inputs := List (String × ByteArray)
abbrev Stamp := String × Nat × Nat

def reviewed : List Stamp := [
  ("source/application/application.omg",
    29619,0xd445c07952ff877d2fff433c703f478e02f3109ce44ea0ffe848e37365d11bad),
  ("source/application/arguments/arguments.omg",
    155182,0xc9eaa0103852c7b19b7634b94f5808e487de3c48f5d58f641b121ab647927eaf),
  ("source/library/core/authority/process_authority.omg",
    388,0xf9c27bf5a518fe65c8f541ad85145b762127d3d3d64823759227ab793d0c7a58),
  ("source/library/system/build.omg",
    144474,0x6dd0a7980411d636c9310faf4e68a7e488c848578a606ac49252fdac41599bcb),
  ("source/library/system/arguments.omg",
    1926,0xebc8052aec9f1380ba3b95d25dcc679422f00b22a476786dd2382f22a35eeeec),
  ("source/library/system/targets/linux_x86_64/arguments.omg",
    2201,0x51e85a12b67b451dfe8406d4ca2aea9e3673434b7978df3bf32f6cd19bbd50f2),
  ("source/library/system/families/linux/argument_reader.omg",
    7408,0x7057ec39631cc460c84c05a9d1c7aebcdd6aefd508796b3a99bd9b514dc2c39d),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/host_imports.rs",
    45204,0x4f33402841737bce678b92d0f863fa1aa685292538709150ebfccf2fa3b5f30e),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/process.rs",
    65268,0x92fecd78e078972f46519cb7c8e1a8df12999b14e4732fd92033118088cc6ca1),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/linux_arguments.rs",
    7075,0x9706d7122a3edaf702033bbce76523d7fcf5b065240d08cf71fce828cacfde9d)]

def stamp (f : String × ByteArray) : Stamp :=
  let bytes := SourceDigest.digest f.2
  (f.1, f.2.size, bytes.data.foldl (fun n b => 256 * n + b.toNat) 0)

structure Numbers where
  openAt : Nat
  read : Nat
  close : Nat
  deriving DecidableEq

def linux : Numbers := ⟨257,0,3⟩

def Numbers.operations (n : Numbers) :=
  [("openat","OpenAt",n.openAt,56), ("read","Read",n.read,63), ("close","Close",n.close,57)]

def Numbers.bindings (n : Numbers) : String :=
  let bind := fun ((op,_,number,_) : String × String × Nat × Nat) =>
    "    Build::bind_native::<|linux_x86_64_arguments_impl|::LinuxX64CommandLineIo::" ++ op ++
    ">(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: " ++ toString number ++ " });\n"
  String.join (n.operations.map bind) ++
    "    Build::select_provider::<|arguments|::CommandLine, " ++
    "|linux_x86_64_arguments_impl|::LinuxX64CommandLine>(builder, linux_x86_64);\n" ++
    "    Build::select_provider::<|arguments|::ProcessArgumentReader, " ++
    "|linux_x86_64_arguments_impl|::LinuxX64ArgumentReader>(builder, linux_x86_64);\n"

def Numbers.selector (n : Numbers) : String :=
  let arm := fun ((_,op,number,other) : String × String × Nat × Nat) =>
    "            (TargetProfile::LinuxX64, " ++ toString number ++
    ") | (TargetProfile::LinuxArm64, " ++ toString other ++ ") => Some(Self::" ++ op ++ "),\n"
  "        match (system_call.target, system_call.number) {\n" ++
    String.join (n.operations.map arm) ++ "            _ => None,\n        }"

-- Match the complete winning branch. A checked declaration alone cannot
-- put the slot in the synchronous list. The bind must succeed first.
def installation := r#"                if let Some(adapter) = process::LinuxCommandLineImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    &context.guest_arguments,
                    std::sync::Arc::clone(&linux_argument_files),
                )? {
                    instance.bind_import(*slot, adapter)?;
                    // This installation owns the cursor table. These adapters
                    // use immutable guest arguments, never host file I/O or
                    // guest callbacks. Only the installed adapter earns a fact.
                    if binding
                        .system_call()
                        .is_some_and(|call| call.target == TargetProfile::LinuxX64)
                    {
                        installed.synchronous.push(*slot);
                    }
                    continue;
                }"#

def once (text part : String) : Bool :=
  match text.splitOn part with
  | [_,_] => true
  | _ => false

def source (fs : Inputs) (n : Nat) : Option String := do
  let (_,bytes) ← fs[n]?
  String.fromUTF8? bytes

def structural (fs : Inputs) : Bool := Id.run do
  let some sdk := source fs 3 | return false
  let some installer := source fs 7 | return false
  let some adapter := source fs 8 | return false
  let some table := source fs 9 | return false
  return once sdk linux.bindings && once adapter linux.selector &&
    once installer installation &&
    once installer "std::sync::Arc::new(linux_arguments::LinuxArgumentFiles::default())" &&
    once adapter "self.i32_result(self.files.open()?)" &&
    once adapter ".reserve_read(*fd, self.payload.len(), destination.len())?" &&
    once adapter "self.i32_result(self.files.close(*fd)?)" &&
    once adapter "destination[..copy_len].copy_from_slice(&self.payload[range]);" &&
    once table ".lock()" && !(table.contains "try_lock") &&
    once table "drop(offsets);\n                    spare = Vec::with_capacity(capacity);" &&
    (table.splitOn "let mut offsets = self.offsets()?;").length == 4

def check (cli : CliBuild.Inputs) (fs : Inputs) : Bool :=
  CliBuild.check cli && structural fs && decide (fs.map stamp = reviewed)

theorem exact {cli fs} (ok : check cli fs = true) :
    CliBuild.check cli = true ∧ structural fs = true ∧ fs.map stamp = reviewed ∧
    ("process_authority","ProcessArguments") ∈ CliBuild.reaches ∧
    ("process_authority","ProcessArguments") ∈ CliBuild.requests := by
  obtain ⟨pre,pinned⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨valid,shape⟩ := Bool.and_eq_true _ _ |>.mp pre
  obtain ⟨_,_,_,_,_,_,subset,used,_⟩ := CliBuild.exact valid
  exact ⟨valid,shape,of_decide_eq_true pinned,used,subset _ used⟩

theorem changed {cli fs other} (ok : check cli fs = true)
    (edit : fs.map stamp ≠ other.map stamp) : check cli other = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact edit ((exact ok).2.2.1.trans (exact accepted).2.2.1.symm)

#print axioms exact
#print axioms changed

end Omega.Synchronization.Compiler.ArgumentInstallation
