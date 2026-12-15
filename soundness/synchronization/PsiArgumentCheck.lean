import PsiArgumentInstallation

open Omega.Synchronization.Compiler ArgumentInstallation

private def readFiles (root sdk : System.FilePath) : IO Inputs := do
  reviewed.mapM fun (name,_,_) => do
    let base := "source/library/"
    let path := if name.startsWith base then sdk / (name.drop base.length).toString else root / name
    unless (← path.symlinkMetadata).type == .file do
      throw (IO.userError s!"Expected regular argument provider input {name}")
    return (name,← IO.FS.readBinFile path)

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
  let files ← readFiles root (System.FilePath.mk library)
  unless structural files do throw (IO.userError "Unreviewed Linux argument provider or cursor guard")
  unless check cli files do
    for (wanted,found) in reviewed.zip (files.map stamp) do
      if wanted != found then throw (IO.userError s!"Review the argument adapter input {wanted.1}")
    throw (IO.userError "Unreviewed CLI argument source")
  IO.println "Linux x86-64 argument provider sources checked. Executable and installation still unverified."
  controls cli files
