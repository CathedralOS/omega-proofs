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
    30302,0x29883d8565582d40a795dd52f4166d30a5ddb57e33fb7718932349d3f6768b9a),
  ("source/application/arguments/arguments.omg",
    3908,0x9c251f9e4769dcbf96d80b8c3c932f4cdc081772453c123351b85c34dd9e9c88),
  ("source/library/core/authority/process_authority.omg",
    388,0xf9c27bf5a518fe65c8f541ad85145b762127d3d3d64823759227ab793d0c7a58),
  ("source/library/system/build.omg",
    144474,0x6dd0a7980411d636c9310faf4e68a7e488c848578a606ac49252fdac41599bcb),
  ("source/library/system/arguments.omg",
    1560,0xe661ca1febb1d1626cf6071aa87c3ed8ba00874b02d30b8841e272d7da96f53c),
  ("source/library/system/targets/linux_x86_64/arguments.omg",
    2404,0x61bbb9f7dee7195f7dccc1c8f2834687d2cb16f579d79de1a965eebfd01ccaad),
  ("source/library/system/families/linux/argument_reader.omg",
    7408,0x7057ec39631cc460c84c05a9d1c7aebcdd6aefd508796b3a99bd9b514dc2c39d),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/host_imports.rs",
    45660,0xec7da42cdc7797bcff80ce3005ee75d9e80447d9c82e2785ac58b6764fd5da2f),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/process.rs",
    65268,0x92fecd78e078972f46519cb7c8e1a8df12999b14e4732fd92033118088cc6ca1),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/linux_arguments.rs",
    7075,0x9706d7122a3edaf702033bbce76523d7fcf5b065240d08cf71fce828cacfde9d),
  ("source/application/arguments/cursor.omg",
    7282,0x334078a7a94b7cbbf9a87c04eb82ac6cebf2cd77719983b3d681d1560103fbe8),
  ("source/application/arguments/rewrite.omg",
    9022,0xe1cbe1309f71138410b077ed99ba078aa2557506c848c40e75867ea018511867),
  ("source/application/commands/analyze/analyze.omg",
    269069,0x62bab386cfd5bdfecdc0ea6641efb2b8a970572add2917bf275ebca05ca982a5),
  ("source/application/commands/compile/compile.omg",
    20595,0x6d94ee57fa504db6c213c2ad2fc81aa70eada2ef8a17946961025b456010cd44),
  ("source/application/commands/format.omg",
    31402,0x083e7f453f1add59332f2b165dfa58c59234638fb63562fb9a0624c4805d62ad),
  ("source/application/commands/inspect/inspect.omg",
    25274,0x2618d92d5872ea8da08ba0614ae06efdc9fb42361d0ff3c169a58ae971d1fa81),
  ("source/application/commands/run/run.omg",
    39803,0xbf92ddcf76029e50dc0f6c67d02278117563d765638c574dc4fce191c249d2d2),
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

-- Review the indexed reader independently of the separate command line
-- slice API. Keep both parser paths and each command's own call count.
private def indexedReader (fs : Inputs) : Bool := Id.run do
  let some api := source fs 4 | return false
  let some provider := source fs 5 | return false
  let some cursor := source fs 10 | return false
  let calls := [2,1,1,2,1,2,2,5]
  let readers := fs.drop 10
  return once api "public boundary trait ProcessArgumentReader {" &&
    once provider "public LinuxX64ArgumentReader satisfies |arguments|::ProcessArgumentReader {" &&
    once provider "|reader|::read_argument::<LinuxX64ArgumentFile>(index, output)" &&
    once provider "LinuxX64CommandLineIo::read(fd, bytes)" &&
    once provider "LinuxX64CommandLineIo::close(fd)" &&
    (cursor.splitOn "transition next_value(args, scratch)").length == 3 &&
    readers.length == calls.length &&
    (readers.zip calls).all fun ((_,bytes),count) =>
      (String.fromUTF8? bytes).any fun text =>
        (text.splitOn "|argv|::ProcessArgumentReader::read_argument(").length == count + 1

def structural (fs : Inputs) : Bool := Id.run do
  let some app := source fs 0 | return false
  let some parser := source fs 1 | return false
  let some cursor := source fs 10 | return false
  let some sdk := source fs 3 | return false
  let some installer := source fs 7 | return false
  let some adapter := source fs 8 | return false
  let some table := source fs 9 | return false
  return indexedReader fs && once app "blocks? |parser|::parse(@mutable argument[..], @mutable names, @mutable inputs)" &&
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
