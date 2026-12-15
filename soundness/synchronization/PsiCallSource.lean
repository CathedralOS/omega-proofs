import Init

namespace Omega.Synchronization.Compiler.CallSource

structure Import where
  path : String
  alias : String
  explicitAlias : Bool := true
  deriving DecidableEq, Repr

structure Call where
  qualifier : Option String
  name : String
  deriving DecidableEq, Repr

structure Decl where
  name : String
  calls : List Call
  deriving DecidableEq, Repr

structure File where
  imports : List Import
  decls : List Decl
  deriving DecidableEq, Repr

-- The restricted source alphabet is ASCII. Keep hyphens inside a single
-- filename component so "a - b" cannot be mistaken for "a-b".
private def wordChar (c : Char) := c.isAlphanum || c == '_' || c == '-'

private def keywords := ["as", "calling_convention", "capability", "contains", "data",
  "else", "false", "foreign", "host", "if", "let", "library", "loop", "machine",
  "match", "owns", "platform", "public", "return", "self", "state", "struct",
  "target", "transition", "true", "use", "when", "while"]

def identifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun a => a.isAlphanum || a == '_') &&
      !keywords.contains name

private def flush (word : List Char) (acc : List String) :=
  if word.isEmpty then acc else String.ofList word.reverse :: acc

-- Quotes are a single token for the separate Build reader. Only a simple
-- name is allowed inside. No quoted token belongs to a call-source file.
private inductive Mode where
  | normal | line | quoted

private def lex (build : Bool) (input : List Char) (mode : Mode) (word : List Char) (acc : List String) :
    Option (List String) :=
  match mode, input with
  | .quoted, [] => none
  | .quoted, '"' :: cs =>
    if word.isEmpty then none
    else lex build cs .normal [] (("\"" ++ String.ofList word.reverse ++ "\"") :: acc)
  | .quoted, c :: cs => if wordChar c then lex build cs .quoted (c :: word) acc else none
  | _, [] => some (flush word acc).reverse
  | .line, '\n' :: cs => lex build cs .normal [] acc
  | .line, _ :: cs => lex build cs .line [] acc
  | .normal, '/' :: '/' :: cs => lex build cs .line [] (flush word acc)
  | .normal, '.' :: '.' :: cs =>
    let rest := flush word acc
    lex build cs .normal [] (if build then ".." :: rest else "." :: "." :: rest)
  | .normal, ':' :: ':' :: cs => lex build cs .normal [] ("::" :: flush word acc)
  | .normal, '"' :: cs => lex build cs .quoted [] (flush word acc)
  | .normal, c :: cs =>
    if wordChar c then lex build cs .normal (c :: word) acc
    else if " \t\n".contains c then lex build cs .normal [] (flush word acc)
    else if "./;(){}|:@=,".contains c || (build && "[]<>".contains c) then
      lex build cs .normal [] (String.singleton c :: flush word acc)
    else none
termination_by input.length

private def tokenize (build : Bool) (src : ByteArray) : Option (List String) := do
  let bytes := src.data.toList
  guard (bytes.all fun b => b == 9 || b == 10 || (32 ≤ b && b ≤ 126))
  lex build (bytes.map fun b => Char.ofNat b.toNat) .normal [] []

def tokens (src : ByteArray) := tokenize false src
def serviceTokens (src : ByteArray) := tokenize true src

private abbrev Tokens := List String

private def importTokens (i : Import) : Tokens :=
  ["use"] ++ ((i.path.dropEnd 4).toString.splitOn "/").intersperse "/" ++ [".", "omg"] ++
    (if i.explicitAlias then ["as", i.alias] else []) ++ [";"]

private def callTokens (c : Call) : Tokens :=
  (match c.qualifier with | some a => ["|", a, "|", "::"] | none => []) ++ [c.name, "(", ")", ";"]

private def declTokens (d : Decl) : Tokens :=
  ["machine", d.name, "(", ")", "{"] ++ d.calls.flatMap callTokens ++ ["}"]

def render (file : File) : List String :=
  file.imports.flatMap importTokens ++ file.decls.flatMap declTokens

-- A lookahead may propose a production. The reader consumes exactly its
-- spelling, or stops with the whole unconsumed suffix. Every production
-- is nonempty, so the token count suffices even for an empty body.
private def collect {α : Type} (peek : Tokens → Option α) (spell : α → Tokens) :
    Nat → Tokens → List α × Tokens
  | 0, ts => ([], ts)
  | n + 1, ts =>
    match peek ts with
    | none => ([], ts)
    | some x =>
      let k := (spell x).length
      if ts.take k = spell x then
        let (xs, rest) := collect peek spell n (ts.drop k)
        (x :: xs, rest)
      else ([], ts)

private theorem collect_exact {α : Type} (peek : Tokens → Option α) (spell : α → Tokens)
    (n : Nat) (ts : Tokens) :
    ts = (collect peek spell n ts).1.flatMap spell ++ (collect peek spell n ts).2 := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    simp only [collect]
    split
    · rfl
    · next x =>
      split
      · next h =>
        simp only [List.flatMap_cons, List.append_assoc]
        rw [← ih]
        exact ((List.take_append_drop _ ts).symm.trans (congrArg (fun a => a ++ _) h))
      · rfl

private def pathPart (p : String) := !p.isEmpty && p.toList.all wordChar

private def pathImport : Tokens → Option Import
  | part :: "/" :: tail => do
    guard (pathPart part)
    let i ← pathImport tail
    return { i with path := part ++ "/" ++ i.path }
  | stem :: "." :: "omg" :: "as" :: alias :: _ => do
    guard (pathPart stem && identifier alias)
    return ⟨stem ++ ".omg", alias, true⟩
  | stem :: "." :: "omg" :: _ => do
    guard (identifier stem)
    return ⟨stem ++ ".omg", stem, false⟩
  | _ => none

private def peekImport : Tokens → Option Import
  | "use" :: tail => pathImport tail
  | _ => none

private def peekCall : Tokens → Option Call
  | "|" :: alias :: "|" :: "::" :: name :: _ => do
    guard (identifier alias && identifier name)
    return ⟨some alias, name⟩
  | name :: _ => do
    guard (identifier name)
    return ⟨none, name⟩
  | _ => none

private def peekDecl : Tokens → Option Decl
  | "machine" :: name :: "(" :: ")" :: "{" :: body => do
    guard (identifier name)
    let (calls, _) := collect peekCall callTokens body.length body
    return ⟨name, calls⟩
  | _ => none

def parse (src : ByteArray) : Option File := do
  let ts ← tokens src
  let (imports, rest) := collect peekImport importTokens ts.length ts
  let (decls, tail) := collect peekDecl declTokens rest.length rest
  guard (!decls.isEmpty && tail.isEmpty)
  return ⟨imports, decls⟩

theorem parse_exact {src file} (ok : parse src = some file) :
    tokens src = some (render file) := by
  unfold parse at ok
  cases hx : tokens src with
  | none => simp [hx] at ok
  | some ts =>
    have h₁ := collect_exact peekImport importTokens ts.length ts
    cases hi : collect peekImport importTokens ts.length ts with
    | mk imports rest =>
      have h₂ := collect_exact peekDecl declTokens rest.length rest
      cases hd : collect peekDecl declTokens rest.length rest with
      | mk decls tail =>
        simp [hx, hi, hd, guard] at ok
        simp only [hi] at h₁
        simp only [hd] at h₂
        split at ok
        · next h =>
          have eq := Option.some.inj ok
          rw [← eq, h₁, h₂, h.2, List.append_nil]
          rfl
        · contradiction

#guard parse "// empty\nmachine main() {} // done".toUTF8 = some ⟨[], [⟨"main", []⟩]⟩
#guard parse "use dir/worker.omg; use c-d.omg as c; machine m() {|worker|::a(); f();}".toUTF8 =
  some ⟨[⟨"dir/worker.omg", "worker", false⟩, ⟨"c-d.omg", "c", true⟩],
    [⟨"m", [⟨some "worker", "a"⟩, ⟨none, "f"⟩]⟩]⟩
#guard ["", "use m.omg;", "use /a.omg; machine m(){}", "use ../a.omg; machine m(){}",
  "use p-q.omg; machine m(){}", "use {p}/a.omg; machine m(){}", "machine m(){} trailing",
  "machine m(){} // comment\r", "machine m(){} // comment\nx", "machine m(){ |a|: :x(); }",
  "machine m(){ \"x\"(); }", "machine m(){ x(1); }", "machine 1m(){}", "machine true(){}",
  "machine Main(){} /* skipped? */"].all (fun text => (parse text.toUTF8).isNone)

#print axioms parse_exact
end Omega.Synchronization.Compiler.CallSource
