import PsiRustCursor
open Omega.Synchronization.Compiler.RustCursor

private def comparisons (names : List α) : List (Test α) :=
  names.flatMap fun left =>
    [Relation.eq,.ne,.lt,.le,.gt,.ge].flatMap fun op =>
      names.map fun right => ⟨left,op,right⟩

-- Vary every well-typed field in turn. This includes operand reversals,
-- wrong names, strictness changes, and alternate branch destinations.
private def alternatives : List Selector :=
  let keys := comparisons [Key.activeMachine, .activeBlock, .machine, .block]
  let indices := comparisons [Index.nextOperation, .operationCount]
  let results := [Result.operation .nextOperation, .operation .operationCount, .terminator, .invalid]
  let changes :=
    (keys.flatMap fun k => [{required with first := k}, {required with second := k}]) ++
    (indices.flatMap fun i => [{required with limit := i}, {required with last := i}]) ++
    (results.flatMap fun r => [{required with reject := r}, {required with terminal := r},
      {required with ordinary := r}])
  changes.filter (· != required)

private def expect (source : ByteArray) (a b i m k n : Nat) (result : Position) : IO Unit := do
  unless run source a b i m k n == some result do
    throw (IO.userError s!"wrong Rust cursor result for {a},{b},{i} at {m},{k},{n}")

private def malformed (source : ByteArray) : IO Unit := do
  unless (decode source).isNone do throw (IO.userError "accepted malformed Rust selector")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the production cursor.rs path")
  let source ← IO.FS.readBinFile path
  unless check source do throw (IO.userError "Unsupported Rust cursor selector")
  let some text := String.fromUTF8? source | throw (IO.userError "Invalid Rust source")
  expect source 2 3 0 2 3 0 .terminator
  expect source 2 3 1 2 3 0 .invalid
  expect source 2 3 0 2 3 3 (.operation 0)
  expect source 2 3 2 2 3 3 (.operation 2)
  expect source 2 3 3 2 3 3 .terminator
  expect source 2 3 4 2 3 3 .invalid
  expect source 2 3 0 3 3 3 .invalid
  expect source 2 3 3 2 2 3 .invalid
  expect source 2 3 (2^64-1) 2 3 (2^64-2) .invalid
  for p in alternatives do
    unless decode p.render == some p do throw (IO.userError "changed selector failed to parse")
    if check p.render then throw (IO.userError "accepted a changed Rust selector")
  -- Read actual changes to the file in addition to generated variants.
  let replaced := (text.replace "next_operation > operation_count" "operation_count > next_operation").toUTF8
  let redirected := (text.replace "Position::Operation(next_operation)" "Position::Operation(operation_count)").toUTF8
  expect replaced 2 3 4 2 3 3 (.operation 4)
  expect redirected 2 3 0 2 3 3 (.operation 3)
  if check replaced || check redirected then throw (IO.userError "accepted changed Rust semantics")
  let edits := [("pub(super) fn", "pub fn"), ("#[inline]", "#[cfg(test)]"),
    ("active_machine: u64", "active_machine: i64"), ("next_operation: usize", "next_operation: u64"),
    ("machine: u64,\n    block: u64", "block: u64,\n    machine: u64"),
    ("Operation(usize)", "Operation(u32)"), ("||", "&&"), ("if active_machine", "if true || active_machine"),
    ("Position::Invalid", "Position::Invalid /* alternate */"), ("} else {", "} else if false {")]
  for (old, replacement) in edits do
    let changed := (text.replace old replacement).toUTF8
    if changed == source then throw (IO.userError s!"no edit at {old}")
    malformed changed
  malformed (source ++ source)
  malformed (source.push 0)
  malformed (source.set! 0 255)
  for size in [0:source.size] do malformed (source.extract 0 size)
  IO.println s!"rust-cursor bytes={source.size} branches=9 variants={alternatives.length} malformed={edits.length+3} truncated={source.size}"
