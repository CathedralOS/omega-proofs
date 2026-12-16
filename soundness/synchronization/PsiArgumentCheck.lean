import PsiCliInstallation
import PsiPageInstallation
import PsiStorageInstallation
import PsiCliInputs

open Omega.Synchronization.Compiler ArgumentInstallation

private def replace (fs : Inputs) (i : Nat) (before after : String) : IO Inputs := do
  let some (name,_) := fs[i]? | throw (IO.userError "Missing input")
  let some text := source fs i | throw (IO.userError "Invalid input")
  unless once text before do throw (IO.userError s!"Expected one {before} in {name}")
  return fs.set i (name, (text.replace before after).toUTF8)

-- Each revision has its own complete roster. Never allow a mixture of
-- independently recognized files. Reuse the same structural controls.
private def reviewedFiles (hosted : Bool) (fs : Inputs) (stamps : List Stamp) : Bool :=
  decide (fs.map stamp = if hosted then CliInputs.update stamps else stamps)

private def controls (hosted : Bool) (fs : Inputs) : IO Unit := do
  -- Do not rely on the source digests to reject these edits.
  let swapped : Numbers := ⟨257,3,0⟩
  let sdk ← replace fs 3 linux.bindings swapped.bindings
  let rust ← replace fs 8 linux.selector swapped.selector
  let both ← replace sdk 8 linux.selector swapped.selector
  let edits := [sdk,rust,both,
    ← replace fs 1 "|cursor|::next_argument(@mutable args, output, false)" "read_other()",
    ← replace fs 4 "public boundary trait ProcessArgumentReader {" "public boundary trait Other {",
    ← replace fs 5 "read_argument::<LinuxX64ArgumentFile>(index, output)" "read_argument::<Other>(index, output)",
    ← replace fs 5 "LinuxX64CommandLineIo::close(fd)" "0",
    ← replace fs 11 "|argv|::ProcessArgumentReader::read_argument(" "other(",
    ← replace fs 7 installation (installation.replace "instance.bind_import(*slot, adapter)?;" ""),
    ← replace fs 7 installation (installation.replace "TargetProfile::LinuxX64" "TargetProfile::LinuxArm64"),
    ← replace fs 7 installation (installation.replace "installed.synchronous.push" "installed.timers.push"),
    ← replace fs 9 "self.offsets.lock()" "self.offsets.try_lock()",
    ← replace fs 9 "drop(offsets);\n                    spare =" "spare =",
    ← replace fs 8 "self.files.close(*fd)?" "0"]
  for other in edits do
    if structural other then throw (IO.userError "Argument cursor structural check accepted an edit")
  let changed ← replace fs 9 "let count = requested.min(payload_len - start);" "let count = requested;"
  unless structural changed && !reviewedFiles hosted changed reviewed do
    throw (IO.userError "Cursor arithmetic escaped the full source review")
  IO.println s!"Argument adapter refused {edits.length} structural changes and a cursor arithmetic edit."

-- Reverse the two acquisitions without changing either mutex or
-- removing error handling. Check both the charge and refund code.
private def reversed (block divider : String) : IO String := do
  let [shared,rest] := block.splitOn divider | throw (IO.userError "Missing lock order")
  return divider ++ rest ++ "\n" ++ shared

private def pages (hosted : Bool) (cli : CliBuild.Inputs) (shared files : Inputs) : IO Unit := do
  let target := "linux_x86_64"
  let accepted := PageInstallation.structural shared files &&
    reviewedFiles hosted files PageInstallation.reviewed
  let op := if hosted then PageInstallation.select accepted else PageInstallation.operation cli shared files
  unless op target 9 = some .allocate ∧ op target 11 = some .release do
    throw (IO.userError "Unreviewed Linux page provider, allocation ledger or accounting lock")
  if (op "linux_arm64" 9).isSome || (op target 222).isSome then
    throw (IO.userError "Unreviewed page target or syscall accepted")
  let swapped : PageInstallation.Numbers := ⟨11,9⟩
  let linux := PageInstallation.linux
  let sdk ← replace shared 3 linux.bindings swapped.bindings
  let adapter ← replace files 4 linux.selector swapped.selector
  let bind := PageInstallation.bind
  let install := PageInstallation.install
  let consume := PageInstallation.reserve
  let release := PageInstallation.refund
  let reserveOrder ← reversed (consume.replace "\n        Ok((shared, local))" "") "        let local = self"
  let refundOrder ← reversed release "        let mut local = self"
  let edits := [(sdk,files),(shared,adapter),(sdk,adapter),
    (← replace shared 7 "instance.bind_storage_resolver(storage.clone())?;" "",files),
    (← replace shared 7 bind (bind.replace "instance.bind_import(*slot, adapter)?;" ""),files),
    (← replace shared 7 install (install.replace "synchronous" "descriptors"),files),
    (shared,← replace files 0 "|vm|::VirtualMemoryHost::deallocate(move retired)" ""),
    (shared,← replace files 4 "validate_signature(&signature, declaration, binding, operation)?;" ""),
    (shared,← replace files 4 "flags != 34" "flags != 33"),
    (shared,← replace files 5 "allocation.backing.retire()?;" ""),
    (shared,← replace files 6 "allocation.backing.byte_count()?" "0"),
    (shared,← replace files 8 consume (reserveOrder ++ "        Ok((shared, local))")),
    (shared,← replace files 8 release refundOrder),
    (shared,← replace files 8 "self.account.release_storage(self.cells, self.payload_bytes);" "")]
  for (common,other) in edits do
    if PageInstallation.structural common other then throw (IO.userError "Accepted a page provider edit")
  let changed ← replace files 5 "self.next_address = next;" "self.next_address = address;"
  unless PageInstallation.structural shared changed && !reviewedFiles hosted changed PageInstallation.reviewed do
    throw (IO.userError "Allocation address edit escaped full source review")
  IO.println s!"Linux OsPageMemory sources checked. Refused {edits.length} structural changes and an address edit. Execution unverified."

def main (args : List String) : IO Unit := do
  let hosted := args.head? == some "--hosted"
  let [omega,library] := (if hosted then args.drop 1 else args) | throw (IO.userError "Expected Omega checkout and selected SDK")
  let root := System.FilePath.mk omega
  let cli ← CliBuild.readProject (root / "source/application")
  let files ← CliInstallation.readFiles root (System.FilePath.mk library) reviewed
  unless structural files do throw (IO.userError "Unreviewed Linux argument provider or cursor guard")
  unless CliBuild.check cli && reviewedFiles hosted files reviewed do
    for (wanted,found) in reviewed.zip (files.map stamp) do
      if wanted != found then throw (IO.userError s!"Review the argument adapter input {wanted.1}")
    throw (IO.userError "Unreviewed CLI argument source")
  IO.println "Linux x86-64 argument provider sources checked. Executable and installation still unverified."
  controls hosted files
  let extra ← CliInstallation.readFiles root (System.FilePath.mk library) CliInstallation.additional
  unless CliInstallation.structural files extra && reviewedFiles hosted extra CliInstallation.additional do
    throw (IO.userError "Unreviewed CLI StandardError adapter")
  let swap := fun (s : String) => s.replace "number: 1" "number: 0"
  let sdk ← replace files 3 CliInstallation.bindings (swap CliInstallation.bindings)
  let abi ← replace extra 1 CliInstallation.selector
    (CliInstallation.selector.replace "LinuxX64, 1" "LinuxX64, 0")
  let install := CliInstallation.installation
  let route := CliInstallation.route
  let edits := [(sdk,extra),(files,abi),(sdk,abi),
    (← replace files 7 install (install.replace "instance.bind_import(*slot, adapter)?;" ""),extra),
    (← replace files 7 install (install.replace "installed.descriptors.push" "installed.synchronous.push"),extra),
    (files,← replace extra 0 "Raw::write(2, @mutable cell, 1)" "Raw::write(1, @mutable cell, 1)"),
    (files,← replace extra 2 route (route.replace "filesystem.models_standard(*descriptor)" "true")),
    (files,← replace extra 4 "std::io::stderr().lock()" "std::io::stdout().lock()")]
  for (shared,other) in edits do
    if CliInstallation.structural shared other then throw (IO.userError "Accepted a stderr provider edit")
  let changed ← replace extra 4 "destination.try_reserve(count)" "destination.try_reserve(0)"
  unless CliInstallation.structural files changed && !reviewedFiles hosted changed CliInstallation.additional do
    throw (IO.userError "Output allocation edit escaped full source review")
  IO.println s!"Linux StandardError sources checked. Refused {edits.length} structural changes and an allocation edit."
  let pageFiles ← CliInstallation.readFiles root (System.FilePath.mk library) PageInstallation.reviewed
  pages hosted cli files pageFiles
  let storage ← CliInstallation.readFiles root (System.FilePath.mk library) StorageInstallation.additional
  unless StorageInstallation.structural files extra pageFiles storage &&
      reviewedFiles hosted storage StorageInstallation.additional do
    throw (IO.userError "Unreviewed Linux metadata provider or byte-run resolver")
  let changes := [
    ← replace storage 0 "blocks? |fs|::Filesystem::symlink_metadata(path as + |paths|::Path)" "",
    ← replace storage 2 "Syscall { number: 262 }" "Syscall { number: 261 }",
    ← replace storage 3 "visit_synchronization_rows_at(module, entry," "visit_synchronization_rows_at(module, other,",
    ← replace storage 3 "|| self.unbound_external_completions().next().is_some()" "",
    ← replace storage 4 "instance.visit_synchronization_bindings(" "instance.visit_synchronization_dispatch(",
    ← replace storage 4 "&adapters.synchronous," "&adapters.timers,",
    ← replace storage 3 "std::ptr::addr_eq(installed, resolver)" "true",
    ← replace storage 4 "!instance.uses_local_storage(boundary, adapters.storage())" "false",
    ← replace storage 5 "self.byte_run(operation, byte_op, boundary_declaration, handler)?;" "",
    ← replace storage 6 "terminal_semantics::run_slice_contract" "other"]
  for other in changes do
    if StorageInstallation.structural files extra pageFiles other then
      throw (IO.userError "Accepted changed metadata or storage provider")
  let modified ← replace storage 0 "machine query_metadata(" "machine query_other_metadata("
  if reviewedFiles hosted modified StorageInstallation.additional then
    throw (IO.userError "Metadata result edit escaped full source review")
  IO.println s!"Linux metadata and byte-run sources checked. Refused {changes.length} structural edits and a source edit."
