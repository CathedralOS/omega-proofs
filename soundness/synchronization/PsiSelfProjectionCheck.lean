import PsiSelfProjection
import PsiGuardSource

open Omega.Synchronization.Compiler.SelfProjection
open Omega.Synchronization.Psi.GuardSource

private def byte (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n < 256 && toString n == s)
  return n

private def interval : Tokens → Option (Nat × Nat)
  | ["op", "==", s] | [s] => do let n ← byte s; return (n, n)
  | ["op", "<=", hi] => do return (0, ← byte hi)
  | ["op", ">=", lo, "&&", "op", "<=", hi] => do return (← byte lo, ← byte hi)
  | _ => none

private def clause (literal : Bool) (row : Tokens) : Option Rule := do
  let [tests, [value]] := row.splitOn "->" | none
  let guards := tests.splitOn "||"
  if literal then guard (tests.length == 1 && value != "op")
  else guard (guards.all (fun g => g.head? == some "op"))
  let ranges ← guards.mapM interval
  let result ← if value == "op" then some none else some <$> byte value
  return ⟨ranges, result⟩

private def rules (literal : Bool) (tokens : Tokens) : Option (List Rule) := do
  let cases := tokens.splitOn ","
  guard (cases.getLast? == some ["_", "->", "255"])
  cases.dropLast.mapM (clause literal)

private def body (s : Scope) (name signature : String) : Option Tokens := do
  let ts ← s.declarations.lookup name
  let header ← lex ("public machine " ++ name ++ signature)
  guard (header.isPrefixOf ts && ["}", "}"].isSuffixOf ts)
  return (ts.drop header.length).dropLast.dropLast

private def parse (text : String) : Option Projection := do
  let s ← parseScope (← lex text)
  let compiler ← rules false (← body s "source_tag" "(op: u8) -> u8 { match {")
  let term ← rules true (← body s "saved_terminator" "(tag: u8) -> u8 { match tag {")
  let ts ← body s "saved_tag" "(op: u8, imm: u64) -> u8 {
    let event: u64 = (imm >> 8) & 15; match { op == 93 -> match event {"
  let [inside, "," :: outside] := ts.splitOn "}" | none
  return ⟨compiler, ← rules false outside, ← rules true inside, term⟩

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected self-host report source")
  let some p := parse (← IO.FS.readFile path) | throw (IO.userError "Unexpected classifier syntax")
  unless review p do throw (IO.userError "Classifier disagrees with reviewed projection")
  IO.println "Checked 256 source tags, 4096 wire tag/event pairs and 256 terminators."
