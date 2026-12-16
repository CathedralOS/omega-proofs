import PsiCliLock

open Omega.Synchronization.Compiler
open CliBinding CliLock CliServices

-- Exercise PC, completion, adapter and operand equality separately.
-- Include a second, dormant machine which repeats an active boundary.
private def calls : IO Unit := do
  let err : CliPlan.Binding := ⟨1,.syscall stderr⟩
  let fileLock : CliPlan.Binding := ⟨2,.syscall flock⟩
  let done : CliPlan.Binding := ⟨3,.processExit⟩
  let methods := [err,fileLock,done]
  let code : List Control.Description :=
    [⟨1,1,false,[⟨1,[.slot 1 false,.slot 2 false,.slot 3 true]⟩]⟩,
     ⟨2,1,false,[⟨1,[.slot 1 false]⟩]⟩]
  let a : CliBinding.Call := ⟨⟨1,1,0⟩,⟨err,none,some 2,38,4,false⟩⟩
  let b : CliBinding.Call := ⟨⟨1,1,1⟩,⟨fileLock,some 6,none,38,4,false⟩⟩
  let c : CliBinding.Call := ⟨⟨1,1,2⟩,⟨done,none,none,38,5,true⟩⟩
  let d := {a with pc := ⟨2,1,0⟩}
  let table := methods.map project
  let run := fun tab => dispatch CliBuild.expected "linux_x86_64" code tab methods
  unless run table methods [a,b,c,d] do throw (IO.userError "rejected complete dispatch")
  let bad := [
    run table methods [a,b,c], run table methods [a,b,c,a],
    run table methods [b,a,c,d], run table methods [a,b,c,d,d],
    run table methods [{a with site.stream := some 1},b,c,d],
    run table methods [a,{b with site.flags := some 2},c,d],
    run table methods [a,{b with site.flags := none},c,d],
    run table methods [a,b,{c with site.exit := false},d],
    run table methods [a,b,c,{d with site.tag := 37}],
    run table [{err with leaf := .syscall (file "close" 3 [])},fileLock,done] [a,b,c,d],
    run ((8,4,0)::table) methods [a,b,c,d],run table.tail methods [a,b,c,d]]
  if bad.any id then throw (IO.userError "accepted mismatched PC or dispatch")
  IO.println s!"cli-dispatch dormant=checked rejected={bad.length}"

private def bindings (lock : ByteArray) : IO Unit := do
  let some rows := decode lock | throw (IO.userError "unsupported lock")
  let methods := catalog ++ CliPlan.streams
  let mut count := 0
  for m in methods do
    let [r] := rows.filter (fun v => adapter m v.requirement) |
      throw (IO.userError s!"missing or ambiguous Linux adapter {m.name}")
    let req := (r.requirement,r.schema)
    let test := fun changes => binds changes [req] (1,m)
    unless binds rows [req] (1,m) do throw (IO.userError s!"mismatched locator {m.name}")
    let bad := [test [], test [r,r],test [{r with supplier := ""}],
      test [{r with requirement := r.requirement ++ "x"}],
      test [{r with schema := ""}], test [{r with locator := .elf "libc.so.6" m.name "GLIBC_2.2.5"}],
      test [{r with locator := .syscall (m.number+1)}],binds rows [req] (0,m),
      binds rows [req] (2,m), binds rows [req] (1,{m with fact := 253}),
      binds rows [req] (1,{m with grants := [CliPlan.input]})]
    if bad.any id then throw (IO.userError "accepted changed grant or package")
    count := count + bad.length
    for other in methods do
      if other.number == m.number && key other != key m then
        if binds rows [req] (1,other) then throw (IO.userError "aliased syscall")
        count := count + 1
  let malformed := [lock.extract 0 (lock.size-1), lock.push 0, lock.set! 0 0]
  if malformed.any (decode · |>.isSome) then throw (IO.userError "malformed lock")
  IO.println s!"cli-lock native={rows.length} adapters={methods.length} rejected={count+malformed.length}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected a receiver lock")
  calls
  bindings (← IO.FS.readBinFile file)
