import PsiClosure

namespace Omega.Synchronization.Compiler
open Psi

-- A single local AtomicBool with no escaping aliases. Through the shared
-- borrow the helper writes exactly the caller's cell. A read branches to
-- a unit return on true and Trap on false. Only true is publishable.
inductive Effect where
  | direct | helper | fence
  deriving DecidableEq, Repr

abbrev Body := List Effect

def spelling : Effect → String
  | .direct => "cell.value.store(true,Publish);"
  | .helper => "publish(@cell,true);"
  | .fence => "|atomic|::fence(|fence_ordering|::FenceOrdering::Receive);"

private def imports :=
  "use {omega}/language/core/concurrency/atomic.omg; " ++
  "use {omega}/language/core/concurrency/fence_ordering.omg; "
private def cell := "data Cell { value: AtomicBool; } "
private def helper := "machine publish(cell: @Cell, value: bool) { cell.value.store(value, Publish); } "
private def entry := "machine main() crashes? Trap { let cell: Cell; "
private def finish :=
  "let observed: bool = cell.value.load(Receive); " ++
  "transition observed { true -> done(), _ -> bad() } " ++
  "machine done() {} machine bad() crashes Trap { crash Trap; } }"

-- The whole file must have this grammar. No token skipping, source
-- inclusion, block comments, strings, attributes or trailing machines.
def render (body : Body) : String :=
  imports ++ cell ++ (if body.contains .helper then helper else "") ++ entry ++
    String.join (body.map spelling) ++ finish

abbrev Tokens := List String

def tokens (s : String) : Option Tokens := do
  let mut acc : Tokens := []
  let text := s.replace "\r\n" "\n"
  guard (!text.contains '\r')
  for line in text.splitOn "\n" do
    let mut word := ""
    let mut adjacent := false
    for c in ((line.splitOn "//").headD "").toList do
      if c.isAlpha || c == '_' then
        word := word.push c
        adjacent := false
      else
        if !word.isEmpty then
          acc := word :: acc
          word := ""
        if c == ' ' || c == '\t' then
          adjacent := false
        else
          guard ("{}()/.:;,@?|-<>=".toList.contains c)
          let op := (acc.headD "").push c
          if adjacent && ["::", "->", "||"].contains op then
            acc := op :: acc.drop 1
            adjacent := false
          else
            acc := String.singleton c :: acc
            adjacent := true
    if !word.isEmpty then acc := word :: acc
  return acc.reverse

private def strip (ts : Tokens) (text : String) : Option Tokens := do
  let key ← tokens text
  guard (key.isPrefixOf ts)
  return ts.drop key.length

private def instructions : Nat → Tokens → Option Body
  | 0, _ => none
  | n+1, ts => do
    if ts == (← tokens finish) then return []
    let e ← match ts.head? with
      | some "cell" => some Effect.direct
      | some "publish" => some Effect.helper
      | some "|" => some Effect.fence
      | _ => none
    return e :: (← instructions n (← strip ts (spelling e)))

def writes : Effect → Bool
  | .fence => false
  | _ => true

def extract (src : ByteArray) : Option Body := do
  guard (src.size ≤ 16384)
  let text ← String.fromUTF8? src
  let ts ← tokens text
  let decls ← strip ts (imports ++ cell)
  let rest := (strip decls helper).getD decls
  let body ← instructions 63 (← strip rest entry)
  guard (body.any writes && ts == (← tokens (render body)))
  return body

theorem source_exact {src body} (ok : extract src = some body) :
    (String.fromUTF8? src).bind tokens = tokens (render body) ∧ body.any writes = true := by
  obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨text, utf, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨ts, tsOk, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_, printed, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_, valid, b⟩ := Option.bind_eq_some_iff.mp a
  cases Option.some.inj b
  simp [guard, failure] at valid
  obtain ⟨x, mem, write, eq⟩ := valid
  simp [utf, tsOk, printed, eq]
  exact ⟨x, mem, write⟩

#print axioms source_exact

end Omega.Synchronization.Compiler
