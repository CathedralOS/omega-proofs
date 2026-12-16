import PsiArgumentSerial
import PsiSourceDigest
import PsiCliBuild

namespace Omega.Synchronization.Compiler.ArgumentInstallation

-- Source review for the owned Linux x86-64 argument adapter. No evidence
-- from a retained image can name a winning adapter or grant it authority.
-- The entry parser now delegates to a cursor. Pin every CLI source
-- currently invoking read_argument, including command-specific readers.
abbrev Inputs := List (String × ByteArray)
abbrev Stamp := String × Nat × Nat

def reviewed : List Stamp := [
  ("source/application/application.omg",
    29661,0x8777f21c3695cacee38f907c1f88e0ff080878635689c076ac3132d9da0037c8),
  ("source/application/arguments/arguments.omg",
    3881,0x0f4cb274f9e8fce0ada363836c2a1447e39834e667f13c93bfc1e5b00008604f),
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
    45660,0xec7da42cdc7797bcff80ce3005ee75d9e80447d9c82e2785ac58b6764fd5da2f),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/process.rs",
    65268,0x92fecd78e078972f46519cb7c8e1a8df12999b14e4732fd92033118088cc6ca1),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/linux_arguments.rs",
    7075,0x9706d7122a3edaf702033bbce76523d7fcf5b065240d08cf71fce828cacfde9d),
  ("source/application/arguments/cursor.omg",
    4656,0x004e1697a35d99c6aa4b8824adcc4615802dcc552b77d65275fd88343e5f0759),
  ("source/application/arguments/rewrite.omg",
    9022,0xe1cbe1309f71138410b077ed99ba078aa2557506c848c40e75867ea018511867),
  ("source/application/commands/analyze/analyze.omg",
    269069,0x62bab386cfd5bdfecdc0ea6641efb2b8a970572add2917bf275ebca05ca982a5),
  ("source/application/commands/compile/compile.omg",
    20460,0x258663101b6b41b26cf49344d36b6a0617c418aebdcac467598b4e0a28e716a0),
  ("source/application/commands/format.omg",
    31402,0x083e7f453f1add59332f2b165dfa58c59234638fb63562fb9a0624c4805d62ad),
  ("source/application/commands/inspect/inspect.omg",
    25274,0x2618d92d5872ea8da08ba0614ae06efdc9fb42361d0ff3c169a58ae971d1fa81),
  ("source/application/commands/run/run.omg",
    38512,0x7c7b81c3fe8d3d06c7aa05c8eba1b9f58464bc00503c1ac7508a27be29e645b6),
  ("source/application/commands/source.omg",
    22652,0x4070bb50117ea55d85e11cb2411ae136243f1dccbea5462fb7bf325281983c0d)]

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
  let some app := source fs 0 | return false
  let some parser := source fs 1 | return false
  let some cursor := source fs 10 | return false
  let some sdk := source fs 3 | return false
  let some installer := source fs 7 | return false
  let some adapter := source fs 8 | return false
  let some table := source fs 9 | return false
  return once app "blocks? |parser|::parse(@mutable argument[..], @mutable names, @mutable inputs)" &&
    once parser "|cursor|::next_argument(@mutable args, output, false)" &&
    (cursor.splitOn "|argv|::ProcessArgumentReader::read_argument(index, output)").length == 3 &&
    once sdk linux.bindings && once adapter linux.selector &&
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
