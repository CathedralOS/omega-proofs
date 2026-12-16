import PsiCliInstallation

open Omega.Synchronization.Compiler ArgumentInstallation

private def replace (fs : Inputs) (i : Nat) (before after : String) : IO Inputs := do
  let some (name,_) := fs[i]? | throw (IO.userError "Missing input")
  let some text := source fs i | throw (IO.userError "Invalid input")
  unless once text before do throw (IO.userError s!"Expected one {before} in {name}")
  return fs.set i (name, (text.replace before after).toUTF8)

private def controls (cli : CliBuild.Inputs) (fs : Inputs) : IO Unit := do
  -- Do not rely on the source digests to reject these edits.
  let swapped : Numbers := ⟨257,3,0⟩
  let sdk ← replace fs 3 linux.bindings swapped.bindings
  let rust ← replace fs 8 linux.selector swapped.selector
  let both ← replace sdk 8 linux.selector swapped.selector
  let edits := [sdk,rust,both,
    ← replace fs 7 installation (installation.replace "instance.bind_import(*slot, adapter)?;" ""),
    ← replace fs 7 installation (installation.replace "TargetProfile::LinuxX64" "TargetProfile::LinuxArm64"),
    ← replace fs 7 installation (installation.replace "installed.synchronous.push" "installed.timers.push"),
    ← replace fs 9 "self.offsets.lock()" "self.offsets.try_lock()",
    ← replace fs 9 "drop(offsets);\n                    spare =" "spare =",
    ← replace fs 8 "self.files.close(*fd)?" "0"]
  for other in edits do
    if structural other then throw (IO.userError "Argument cursor structural check accepted an edit")
  let changed ← replace fs 9 "let count = requested.min(payload_len - start);" "let count = requested;"
  unless structural changed && !check cli changed do
    throw (IO.userError "Cursor arithmetic escaped the full source review")
  IO.println s!"Argument adapter refused {edits.length} structural changes and a cursor arithmetic edit."

def main (args : List String) : IO Unit := do
  let [omega,library] := args | throw (IO.userError "Expected Omega checkout and selected SDK")
  let root := System.FilePath.mk omega
  let cli ← CliBuild.readProject (root / "source/application")
  let files ← CliInstallation.readFiles root (System.FilePath.mk library) reviewed
  unless structural files do throw (IO.userError "Unreviewed Linux argument provider or cursor guard")
  unless check cli files do
    for (wanted,found) in reviewed.zip (files.map stamp) do
      if wanted != found then throw (IO.userError s!"Review the argument adapter input {wanted.1}")
    throw (IO.userError "Unreviewed CLI argument source")
  IO.println "Linux x86-64 argument provider sources checked. Executable and installation still unverified."
  controls cli files
  let extra ← CliInstallation.readFiles root (System.FilePath.mk library) CliInstallation.additional
  unless CliInstallation.check cli files extra do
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
  unless CliInstallation.structural files changed && !CliInstallation.check cli files changed do
    throw (IO.userError "Output allocation edit escaped full source review")
  IO.println s!"Linux StandardError sources checked. Refused {edits.length} structural changes and an allocation edit."
