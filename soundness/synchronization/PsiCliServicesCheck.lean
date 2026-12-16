import PsiCliPlan

open Omega.Synchronization.Compiler
open Omega.Synchronization.Compiler.CliServices

-- Narrow source recognizers for the pinned Linux x86-64 providers. They
-- check the reviewed inputs, never issue a launch or infer a call graph.
private def read (p : System.FilePath) : IO String := do
  let lines := ((← IO.FS.readFile p).splitOn "\n").map fun l => l.trimAscii.toString
  return String.intercalate " " (lines.filter fun l => !l.isEmpty && !l.startsWith "//")

private def once (s token : String) := (s.splitOn token).length == 2

private def check (name s : String) (accept : String → Bool)
    (edits : List (String × String)) : IO Nat := do
  unless accept s do throw (IO.userError s!"Unreviewed CLI {name}")
  for (a,b) in edits do
    let changed := s.replace a b
    if changed == s || accept changed then
      throw (IO.userError s!"Ineffective CLI {name} control {a}")
  return edits.length

private def grants (s : String) : Option (List CliBuild.Service) := do
  if s == "none" then return []
  (s.splitOn " + ").mapM fun tok => do
    let ["",name] := tok.splitOn "|authority|::" | none
    return fs name

private def traits (s : String) : Option (List ((String × String) × List CliBuild.Service)) := do
  let [_,views,raw] := s.splitOn "boundary trait " | none
  let groups ← [views,raw].mapM fun chunk => do
    let [owner,rest] := chunk.splitOn ": |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> { "
      | none
    let some body := (rest.splitOn " }").head? | none
    let "" :: decls := body.splitOn "machine " | none
    decls.mapM fun line => do
      let [sig,auth] := line.trimAscii.toString.splitOn " reaches " | none
      let [name,_] := sig.splitOn "(" | none
      let [rights,""] := auth.splitOn ";" | none
      return ((owner,name),← grants rights)
  return groups.flatten

private def bindings (s : String) : Option (List (String × String × Nat)) := do
  let marker := "Build::bind_native::<|linux_x86_64_posix_filesystem_impl|::"
  let [_,body] := s.splitOn "machine configure_posix_filesystem(builder: @mutable BuildPlan) { "
    | none
  let some group := (body.splitOn " Build::bind_native::<|linux_arm64_posix_filesystem_impl|::").head?
    | none
  let "" :: calls := group.splitOn marker | none
  guard ((s.splitOn marker).length == calls.length + 1)
  calls.mapM fun row => do
    let [who,rest] := row.trimAscii.toString.splitOn
      ">(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: " | none
    let [owner,name] := who.splitOn "::" | none
    let [num,""] := rest.splitOn " });" | none
    let n ← num.toNat?
    guard (toString n == num)
    return (owner,name,n)

private def filesystem (sdk decls : String) : Option (List Method) := do
  let declarations ← traits decls
  let leaves ← bindings sdk
  guard (declarations.length == leaves.length)
  leaves.mapM fun (owner,name,n) => do
    let [(_,perms)] := declarations.filter (·.1 == (owner,name)) | none
    return ⟨owner,name,n,perms,4⟩

private def system (s : String) : Bool :=
  (catalog.take 6 ++ CliPlan.streams ++ CliPlan.unused).all fun m =>
    let vm := m.owner == "LinuxX64VirtualMemoryIo"
    let modName := if vm then "linux_x86_64_virtual_memory_impl" else
      if m.owner == stderr.owner then "stderr" else
      if m.owner == "LinuxX86ConsoleIo" then "console" else
      if m.owner == "LinuxX64TimeRead" then "linux_x86_64_time_read" else "linux_x86_64_arguments_impl"
    let pad := if vm then " " else ""
    let token := "Build::bind_native::<|" ++ modName ++ "|::" ++ m.owner ++ "::" ++ m.name ++ ">("
    once s token && s.contains (token ++ pad ++
      "builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: " ++
      toString m.number ++ " }" ++ pad ++ ");")

-- read/write dispatch through DescriptorOperation. Check the other 24
-- against the target table and the Linux interpreter's kernel_call arms.
private def kernel := files.filter (·.number > 1)

private def target (s : String) : Bool := Id.run do
  let [_,rest] := s.splitOn "Some(match (target, number) { " | return false
  let [body,_] := rest.splitOn "_ => return None," | return false
  let "" :: arms := body.splitOn "(LinuxX64, " | return false
  let decoded := arms.mapM fun arm => do
    let [num,rest] := arm.splitOn ") | (LinuxArm64, " | none
    let [other,tag] := rest.splitOn ") => Self::" | none
    guard (other.toNat?.isSome)
    let [name,""] := tag.trimAscii.toString.splitOn "," | none
    return (num,name)
  let some rows := decoded | return false
  return rows.length == kernel.length && kernel.all fun m =>
    rows.contains (toString m.number,m.name.capitalize)

private def adapter (s : String) : Bool :=
  (kernel.all fun m => once s ("Op::" ++ m.name.capitalize ++ " => (&[")) &&
  once s "Op::Flock => (&[Fd, I32], STATUS, Status)" &&
  once s ("let Some(operation) = LinuxFilesystemOperation::from_syscall(system_call.target, " ++
    "system_call.number) else { return Ok(None); }; let call = kernel_call(operation);")

private def recoverySource (s : String) : Bool :=
  once s "|fs|::Filesystem::try_lock(" &&
  once s ("let locked: |fs|::TryLockResult = blocks? |fs|::Filesystem::try_lock(opened.file); " ++
    "let held: bool = blocks? still_held(@lease); transition held && regular(actual) && " ++
    "actual.nlink == 1 && (create || same(owner, actual)) && (locked in |fs|::TryLockResult::Acquired) " ++
    "{ true -> Access::Locked { lease: lease, file: opened.file }, false -> { " ++
    "let closed: |custody|::HostUnitOutcome = blocks? |custody|::close_file(opened.file); " ++
    "match closed.status == |custody|::HOST_OK && (locked in |fs|::TryLockResult::WouldBlock) " ++
    "{ true -> Access::Busy, false -> Access::Unavailable } } }")

private def posix (s : String) : Bool :=
  once s ("machine try_lock(file: |filesystem|::File) -> |filesystem|::TryLockResult { " ++
    "mutable context: PosixFilesystem; posix_filesystem_try_lock(@mutable context, file) }") &&
  once s ("machine posix_filesystem_try_lock(filesystem: @mutable PosixFilesystem, " ++
    "file: |filesystem|::File) -> |filesystem|::TryLockResult { " ++
    "filesystem.file_fd = posix_filesystem_descriptor(file); " ++
    "let rc: i32 = |raw|::PosixFilesystemHost::lock_file(filesystem.file_fd, 6); " ++
    "filesystem.lock_errno = posix_filesystem_native_error_code_i32(rc); " ++
    "transition rc == 0 { true -> acquired(), _ -> contended(filesystem, rc) } " ++
    "machine acquired() -> |filesystem|::TryLockResult { |filesystem|::TryLockResult::Acquired } " ++
    "machine contended(filesystem: @mutable PosixFilesystem, rc: i32) -> |filesystem|::TryLockResult " ++
    "{ transition filesystem.lock_errno == |raw|::PosixFilesystemTarget::would_block_error() " ++
    "{ true -> would_block(), _ -> failed(rc) } } " ++
    "machine would_block() -> |filesystem|::TryLockResult { |filesystem|::TryLockResult::WouldBlock }")

private def selections (s : String) : Bool :=
  ["|filesystem|::Filesystem, |posix_filesystem_adapter|::FilesystemPosixProvider",
   "|posix_filesystem_host|::PosixFilesystemHost, |linux_x86_64_posix_filesystem|::LinuxX8664PosixFilesystem",
   "|arguments|::CommandLine, |linux_x86_64_arguments_impl|::LinuxX64CommandLine",
   "|arguments|::ProcessArgumentReader, |linux_x86_64_arguments_impl|::LinuxX64ArgumentReader",
   "|vm|::VirtualMemoryHost, |linux_x86_64_virtual_memory_impl|::LinuxX64VirtualMemory",
   "|console|::Console, |console|::LinuxX86Console",
   "|stderr|::ErrorConsole, |stderr|::LinuxX86ErrorConsole",
   "|process|::ProcessExit, |process_exit|::NativeProcessExit",
   "|time_host|::TimeHost, |linux_x86_64_time_host|::LinuxX8664TimeHost"].all fun providers =>
     once s ("Build::select_provider::<" ++ providers ++ ">(builder, linux_x86_64);")

private def stream (err : Bool) (s : String) : Bool := Id.run do
  let owner := if err then "LinuxX86ErrorIo" else "LinuxX86ConsoleIo"
  let [_,rest] := s.splitOn ("boundary trait " ++ owner ++ ": ") | return false
  let some body := (rest.splitOn " }").head? | return false
  let fd := if err then "2" else "1"
  let service := if err then "|process|::StandardError;" else "|process|::StandardOutput;"
  return once body ("requires descriptor == " ++ fd ++ " && count <= 4 reaches " ++ service) &&
    once body ("requires descriptor == " ++ fd ++ " && buffer.length <= 2147479552 reaches " ++ service) &&
    (err || (once body "requires descriptor == 0 && count <= 4 reaches |process|::StandardInput blocks?;" &&
      once body "requires descriptor == 0 && buffer.length <= 2147479552 reaches |process|::StandardInput blocks?;"))

-- Exercise the contract with synthetic independent site and installation
-- lists. These are negative controls, never observations of an execution.
private def testPlan (src : CliBuild.Inputs) : IO Nat := do
  let out : CliPlan.Binding := ⟨1,.syscall stderr⟩
  let fileLock : CliPlan.Binding := ⟨2,.syscall flock⟩
  let exit : CliPlan.Binding := ⟨3,.processExit⟩
  let other : CliPlan.Binding := ⟨1,.syscall (view "write" 1 writeGrant)⟩
  let err : CliPlan.Site := ⟨out,none,some 2,38,4,false⟩
  let op : CliPlan.Site := ⟨fileLock,some 6,none,38,4,false⟩
  let stop : CliPlan.Site := ⟨exit,none,none,38,5,true⟩
  let slots := [out,fileLock,exit]
  let sites := [err,op,stop]
  let test := CliPlan.check src "linux_x86_64" catalog
  unless test slots slots sites do throw (IO.userError "Refused CLI service control")
  let bad := [test slots [] sites, test slots [other,fileLock,exit] sites, test slots slots [],
    test slots slots [{err with binding := other}], test slots slots [{op with flags := some 2}],
    test slots slots [{op with flags := none}], test slots slots [{err with stream := some 1}],
    test slots slots [{err with fact := 11}], test slots slots [{err with tag := 0}],
    test slots slots [{stop with exit := false}], test slots slots [{err with exit := true}],
    test (other::slots) (other::slots) sites,
    test (slots.reverse) slots sites,
    CliPlan.check src "linux_arm64" catalog slots slots sites,
    CliPlan.check src "linux_x86_64" catalog.reverse slots slots sites] ++
    CliPlan.unused.map fun m =>
      let table := (⟨4,.syscall m⟩ : CliPlan.Binding) :: slots
      test table table sites
  if bad.any id then throw (IO.userError "Accepted CLI provider substitution")
  return bad.length

def main (args : List String) : IO Unit := do
  let [dir,lib] := args | throw (IO.userError "Expected Omega and SDK roots")
  let root := System.FilePath.mk dir
  let sys := System.FilePath.mk lib / "system"
  let linux := sys / "targets/linux_x86_64"
  let rust := root / "source-rust/subsystems"
  let host := rust / "interpreter/host"
  let targets := rust / "compiler/psi-to-code/targets"
  let src ← CliBuild.readProject (root / "source/application")
  let sdk ← read (sys / "bindings/filesystem_posix.omg")
  let decls ← read (linux / "posix_filesystem_native.omg")
  let valid := fun s d => (filesystem s d).any (fun ms => review src "linux_x86_64" (catalog.take 6 ++ ms))
  let mut controls ← check "filesystem bindings" sdk (valid · decls)
    [("number: 73 ","number: 72 "),("number: 217 ","number: 0 "),
     ("Linux::openat>","Linux::close>"),("LinuxX86ByteViews::read>","Linux::read>")]
  controls := controls + (← check "declarations" decls (fun d => valid sdk d &&
    once d "machine flock(fd: i32, operation: i32) -> i32 reaches none { PosixFilesystemLinux::flock(fd, operation) }")
    [("::FilesystemMetadataQuery;","::DirectoryEnumeration;"),("::FilesystemContentWrite;","::FilesystemContentRead;"),
     ("::flock(fd, operation)","::flock(fd, 2)"),("machine dup(","machine unknown(")])
  controls := controls + (← check "system bindings" (← read (sys / "build.omg")) system
    [("LinuxX64CommandLineIo::close>","LinuxX64CommandLineIo::dup>"),("LinuxX86ErrorIo::write>","LinuxX86ErrorIo::read>"),
     ("LinuxX64VirtualMemoryIo::munmap>","LinuxX64VirtualMemoryIo::mmap>")])
  controls := controls + (← check "target" (← read (targets / "target/src/linux_filesystem.rs")) target
    [("(LinuxX64, 73)","(LinuxX64, 74)"),("=> Self::Flock,","=> Self::Dup,")])
  controls := controls + (← check "descriptor IO" (← read (targets / "runtime-abi/src/descriptor_io.rs"))
    (fun s => once s ("(TargetProfile::LinuxX64, 0) | (TargetProfile::LinuxArm64, 63) => DescriptorOperation::Read, " ++
      "(TargetProfile::LinuxX64, 1) | (TargetProfile::LinuxArm64, 64) => { DescriptorOperation::Write }"))
    [("LinuxX64, 1)","LinuxX64, 2)")])
  controls := controls + (← check "dispatch" (← read (host / "src/execution/host_imports/filesystem/linux.rs")) adapter
    [("Op::Flock => (&[Fd, I32]", "Op::Flock => (&[Fd]"),("kernel_call(operation);","kernel_call(Op::Dup);")])
  controls := controls + (← check "mapped provider" (← read (host / "native-worker/src/host_filesystem/mapped.rs"))
    (once · "(Op::Flock, [Descriptor(_), Value(_)]) => { fs.raw_call(number, operands, KernelResult::Status) }")
    [("raw_call(number, operands, KernelResult::Status)","raw_call(0, operands, KernelResult::Status)")])
  controls := controls + (← check "recovery" (← read (root / "source/application/commands/packages/recovery.omg"))
    recoverySource [("::try_lock(opened.file)", "::lock(opened.file)"),("::Acquired)", "::WouldBlock)"),
      ("::Busy,", "::Locked,"),("::close_file(opened.file)", "::close_file(other)")])
  controls := controls + (← check "POSIX flags" (← read (sys / "families/posix/filesystem_adapter.omg")) posix
    [("file_fd, 6);","file_fd, 2);"),("rc == 0","rc != 0"),("true -> would_block()","true -> acquired()")])
  controls := controls + (← check "target flags" (← read (linux / "posix_filesystem.omg"))
    (once · ("machine lock_file(fd: i32, operation: i32) -> i32 { " ++
      "|linux_fs|::posix_lock_file::<|operations|::LinuxX8664PosixFilesystemIo>(fd, operation) }"))
    [("FilesystemIo>(fd, operation)", "FilesystemIo>(fd, 2)")])
  controls := controls + (← check "Linux flags" (← read (sys / "families/linux/posix_filesystem_native.omg"))
    (once · ("public machine posix_lock_file<const Io: LinuxPosixFilesystemIo>(fd: i32, operation: i32) -> i32 " ++
      "{ Io::flock(fd, operation) }")) [("Io::flock(fd, operation)", "Io::flock(fd, 2)")])
  controls := controls + (← check "provider selection" (← read (sys / "build.omg")) selections
    [("::LinuxX8664TimeHost>","::OtherTime>"),("::NativeProcessExit>","::OtherExit>"),
     ("::FilesystemPosixProvider>","::OtherProvider>")])
  controls := controls + (← check "console" (← read (sys / "console.omg")) (stream false)
    [("descriptor == 1","descriptor == 2"),("descriptor == 0","descriptor == 1")])
  controls := controls + (← check "stderr" (← read (sys / "stderr.omg")) (stream true)
    [("descriptor == 2","descriptor == 1")])
  controls := controls + (← check "argument grants" (← read (linux / "arguments.omg"))
    (once · ("boundary trait LinuxX64CommandLineIo: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> { " ++
      "machine openat( dirfd: i32, path: @[u8; 20], flags: i32, mode: i32 ) -> i32 reaches |process|::ProcessArguments; " ++
      "machine read( fd: i32, buffer: @mutable [u8] ) -> i64 reaches |process|::ProcessArguments; " ++
      "machine close( fd: i32 ) -> i32 reaches none;"))
    [("-> i32 reaches none;", "-> i32 reaches |process|::ProcessArguments;"),
     ("-> i64 reaches |process|::ProcessArguments;", "-> i64 reaches none;")])
  controls := controls + (← check "page grants" (← read (linux / "virtual_memory.omg"))
    (once · ("boundary trait LinuxX64VirtualMemoryIo: |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling> { " ++
      "machine mmap(addr: u64, len: u64, prot: u64, flags: u64, fd: i64, offset: u64) -> i64 reaches |vm|::OsPageMemory; " ++
      "machine munmap(addr: u64, len: u64) -> i64 reaches |vm|::OsPageMemory; }"))
    [("-> i64 reaches |vm|::OsPageMemory;", "-> i64 reaches none;")])
  controls := controls + (← check "exit" (← read (sys / "process_exit.omg"))
    (once · ("public NativeProcessExit satisfies |process_exit|::ProcessExit { " ++
      "machine exit_process(return_code: i32) -> |never|::Never reaches |process_exit|::ProcessExit " ++
      "{ |exit_primitive|::ProcessExitPrimitive(return_code); } }"))
    [("ProcessExitPrimitive(return_code)","ProcessExitPrimitive(0)")])
  controls := controls + (← check "time services" (← read (linux / "time_host_native.omg"))
    (once · ("machine clock_gettime(clock_id: u32, instant: @mutable |linux_time|::LinuxTimeHostInstant) -> i64 " ++
      "reaches |time_host|::TimeHost; machine poll(descriptors: u64, descriptor_count: u32, " ++
      "timeout_milliseconds: i32) -> i32 reaches |time_host|::TimeHost blocks?;"))
    [("TimeHost blocks?;","TimeHost;")])
  controls := controls + (← check "adapter classes" (← read (host / "src/execution/host_imports/host_imports.rs"))
    (fun s => once s ("bind_reviewed!( descriptors, filesystem::linux::LinuxFilesystemImport::admit( " ++
      "&context.filesystem, program, declaration, binding, layouts, ) );") &&
      once s ("let timer = adapter.is_timer_poll(); instance.bind_import(*slot, adapter)?; " ++
      "if timer { installed.timers.push(*slot); }"))
    [("descriptors, filesystem::linux::","synchronous, filesystem::linux::"),
     ("if timer { installed.timers","if !timer { installed.timers")])
  let substitutions ← testPlan src
  IO.println (s!"hosted-cli linux_x86_64 source-services={CliBuild.unavailable.length}/9 leaves={catalog.length} " ++
    s!"filesystem={files.length} recovery-flags=6 rejected={controls} " ++
    s!"requested={CliBuild.requests.length} entry={CliBuild.reaches.length} plan-rejected={substitutions} executable=unverified")
