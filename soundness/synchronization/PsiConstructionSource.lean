import Init

namespace Omega.Synchronization.Compiler.Construction

structure WaitDecl where
  file : String
  name : String
  calls : List String
  deriving DecidableEq, Repr

/-!
This is a projection of the marked part of the Construction source grammar.
The caller binds the complete input bytes. Unmarked expression tokens remain
opaque, but delimiters, machine scopes and every wait site are checked here.
-/

private inductive Mode where
  | code | line | literal

private def flush (rev : List Char) (out : List String) :=
  if rev.isEmpty then out else String.ofList rev.reverse :: out

-- A literal contributes one opaque token so that removing it cannot assemble
-- a name or a path. The only supported string escape is a newline escape.
private def lex (input : List Char) (mode : Mode) (rev : List Char) (out : List String) :
    Option (List String) :=
  match mode, input with
  | .literal, [] | .literal, '\n' :: _ => none
  | .literal, '\\' :: 'n' :: cs => lex cs .literal [] out
  | .literal, '\\' :: _ => none
  | .literal, '"' :: cs => lex cs .code [] ("\"\"" :: out)
  | .literal, _ :: cs => lex cs .literal [] out
  | _, [] => some (flush rev out).reverse
  | .line, '\n' :: cs => lex cs .code [] out
  | .line, _ :: cs => lex cs .line [] out
  | .code, '/' :: '/' :: cs => lex cs .line [] (flush rev out)
  | .code, '/' :: '*' :: _ | .code, '*' :: '/' :: _ => none
  | .code, '"' :: cs => lex cs .literal [] (flush rev out)
  | .code, ':' :: ':' :: cs => lex cs .code [] ("::" :: flush rev out)
  | .code, '-' :: '>' :: cs => lex cs .code [] ("->" :: flush rev out)
  | .code, '=' :: '=' :: cs => lex cs .code [] ("==" :: flush rev out)
  | .code, '!' :: '=' :: cs => lex cs .code [] ("!=" :: flush rev out)
  | .code, '<' :: '=' :: cs => lex cs .code [] ("<=" :: flush rev out)
  | .code, '>' :: '=' :: cs => lex cs .code [] (">=" :: flush rev out)
  | .code, '?' :: cs =>
    if String.ofList rev.reverse == "blocks" then lex cs .code [] ("blocks?" :: out)
    else none
  | .code, c :: cs =>
    if c.isAlphanum || c == '_' then lex cs .code (c :: rev) out
    else if " \t\n".contains c then lex cs .code [] (flush rev out)
    else if "!%&()*+,-./:;<=>@[]{|}".contains c then
      lex cs .code [] (String.singleton c :: flush rev out)
    else none
termination_by input.length

def tokens (bytes : ByteArray) : Option (List String) := do
  let data := bytes.data.toList
  guard (data.all fun b => b == 9 || b == 10 || (32 ≤ b && b ≤ 126))
  lex (data.map fun b => Char.ofNat b.toNat) .code [] []

def unsupported (word : String) : Bool :=
  ["blocks", "suspends", "suspend", "await", "crashes", "foreign", "extern",
   "spawn", "interrupt", "callback"].contains word

private def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_') &&
      !unsupported s && !["_", "machine", "use", "const", "data", "public",
       "true", "false", "as", "let", "match", "transition", "mutable",
       "reaches", "requires", "ensures", "terminates", "by"].contains s

private def value (s : String) := identifier s || s.toNat?.isSome

private def argument : List String → Bool
  | [v] => value v
  | ["@", "mutable", v] => identifier v
  | [v, "as", ty] => value v && (ty == "u8" || ty == "u64")
  | [x, op, y] => value x && (op == "+" || op == "-") && value y
  | _ => false

-- The argument lookahead never consumes tokens from the scope walk.
private def arguments : List String → List String → Bool → Bool
  | [], _, _ => false
  | ")" :: rest, rev, first =>
      ((first && rev.isEmpty) || argument rev.reverse) &&
        [";", ",", "}"].contains (rest.headD "")
  | "," :: rest, rev, _ =>
      if argument rev.reverse then arguments rest [] false else false
  | t :: rest, rev, first =>
      if rev.length < 3 then arguments rest (t :: rev) first else false

private def target : List String → Option String
  | "|" :: a :: "|" :: "::" :: ty :: "::" :: name :: "(" :: rest =>
      if identifier a && identifier ty && identifier name && arguments rest [] true
      then some (a ++ "::" ++ ty ++ "::" ++ name) else none
  | "|" :: a :: "|" :: "::" :: name :: "(" :: rest =>
      if identifier a && identifier name && arguments rest [] true
      then some (a ++ "::" ++ name) else none
  | name :: "(" :: rest =>
      if identifier name && arguments rest [] true then some name else none
  | _ => none

private inductive Region where
  | top | exported | dependency | constant | dataName | dataOpen | fields
  | machineName | openParams | params | afterParams | contract | body | children
  deriving BEq

private structure Frame where
  name : String
  marked : Bool := false

private structure Scope where
  region : Region := .top
  frames : List Frame := []
  declared : List String := []
  closers : List String := []
  prev : String := ""

private def Scope.balance (s : Scope) (t : String) : Option Scope :=
  match t with
  | "(" => some { s with closers := ")" :: s.closers }
  | "[" => some { s with closers := "]" :: s.closers }
  | "{" => some { s with closers := "}" :: s.closers }
  | ")" | "]" | "}" =>
    match s.closers with
    | c :: cs => if t == c then some { s with closers := cs } else none
    | [] => none
  | _ => some s

private def Scope.advance (s : Scope) (t : String) : Option Scope := do
  let s := { s with prev := t }
  if t == "machine" then
    guard (s.closers.isEmpty && [.top, .exported, .body, .children].contains s.region)
    return { s with region := .machineName }
  match s.region with
  | .top | .exported =>
    match t with
    | "public" => guard (s.region == .top); return { s with region := .exported }
    | "use" => guard (s.region == .top); return { s with region := .dependency }
    | "const" => return { s with region := .constant }
    | "data" => return { s with region := .dataName }
    | _ => none
  | .dependency | .constant =>
    if t == ";" && s.closers.isEmpty then return { s with region := .top }
    s.balance t
  | .dataName =>
    guard (identifier t)
    return { s with region := .dataOpen }
  | .dataOpen =>
    guard (t == "{")
    return { s with region := .fields }
  | .fields =>
    if t == "}" && s.closers.isEmpty then return { s with region := .top }
    s.balance t
  | .machineName =>
    guard (identifier t)
    let name := match s.frames with
      | [] => t
      | f :: _ => f.name ++ "::" ++ t
    guard (!s.declared.contains name)
    return { s with region := .openParams, frames := { name } :: s.frames, declared := name :: s.declared }
  | .openParams =>
    guard (t == "(")
    return { s with region := .params }
  | .params =>
    if t == ")" && s.closers.isEmpty then return { s with region := .afterParams }
    guard (t != "{" && t != ";")
    s.balance t
  | .afterParams =>
    if t == "{" then return { s with region := .body }
    guard (["->", "reaches", "requires", "ensures", "terminates"].contains t)
    return { s with region := .contract }
  | .contract =>
    if t == "{" && s.closers.isEmpty then return { s with region := .body }
    guard (t != "{" && t != ";")
    s.balance t
  | .body | .children =>
    if t == "}" && s.closers.isEmpty then
      let _ :: fs := s.frames | none
      -- A machine's nested declarations form a suffix of its body.
      return { s with region := if fs.isEmpty then .top else .children, frames := fs }
    guard (s.region == .body && t != "public")
    s.balance t

/-- A missing target denotes the declaration's own marker. -/
structure Mark where
  owner : String
  target : Option String
  deriving DecidableEq, Repr

/-- The outer option rejects malformed sites. The inner option distinguishes
declaration from call, with no reliance on the scope stack. -/
def site (rest : List String) : Option (Option String) :=
  if rest.head? == some "{" then some none else (target rest).map some

def sites : List String → List (Option (Option String))
  | [] => []
  | t :: ts => if t == "blocks?" then site ts :: sites ts else sites ts

private def Scope.mark (s : Scope) (call : Option String) : Option (Scope × String) := do
  let f :: fs := s.frames | none
  match s.region, call with
  | .afterParams, none | .contract, none =>
    guard (!f.marked && s.closers.isEmpty && (s.prev == ")" || s.prev == "]" || value s.prev))
    return ({ s with region := .contract, frames := { f with marked := true } :: fs, prev := "blocks?" }, f.name)
  | .body, some _ =>
    guard (f.marked && s.closers.all (· == "}") && ["{", "=", "->", ";"].contains s.prev)
    return ({ s with prev := "blocks?" }, f.name)
  | _, _ => none

private def scan : List String → Scope → List Mark → Option (List Mark)
  | [], s, rev =>
    if s.region == .top && s.frames.isEmpty && s.closers.isEmpty then some rev.reverse else none
  | t :: ts, s, rev =>
    if unsupported t then none
    else if t == "blocks?" then
      match site ts with
      | none => none
      | some call =>
        match s.mark call with
        | some (s', name) => scan ts s' (⟨name, call⟩ :: rev)
        | none => none
    else
      match s.advance t with
      | some s' => scan ts s' rev
      | none => none

def project (ts : List String) := scan ts {} []

def callsOf (marks : List Mark) (owner : String) :=
  marks.filterMap fun m => if m.owner == owner then m.target else none

def owners (marks : List Mark) :=
  marks.filterMap fun m => if m.target.isNone then some m.owner else none

def rowsOf (file : String) (marks : List Mark) : List WaitDecl :=
  (owners marks).map fun name => ⟨file, name, callsOf marks name⟩

def rowMarks (row : WaitDecl) : List Mark :=
  ⟨row.name, none⟩ :: row.calls.map (fun call => ⟨row.name, some call⟩)

def extract (file : String) (bytes : ByteArray) : Option (List WaitDecl) := do
  let ts ← tokens bytes
  let marks ← project ts
  let names := owners marks
  guard names.Nodup
  let rows := rowsOf file marks
  guard (rows.flatMap rowMarks = marks)
  return rows

private theorem scan_exact (ts : List String) (s : Scope) (rev ms : List Mark)
    (ok : scan ts s rev = some ms) :
    ms.map (fun m => some m.target) = rev.reverse.map (fun m => some m.target) ++ sites ts ∧
    ∀ t ∈ ts, unsupported t = false := by
  induction ts generalizing s rev with
  | nil =>
    simp only [scan] at ok
    split at ok <;> simp_all [sites]
  | cons t ts ih =>
    simp only [scan] at ok
    split at ok
    · contradiction
    rename_i safe
    have ht : unsupported t = false := by simpa using safe
    split at ok
    · rename_i marked
      cases hx : site ts with
      | none => simp [hx] at ok
      | some call =>
        cases hm : s.mark call with
        | none => simp [hx, hm] at ok
        | some result =>
          obtain ⟨s', name⟩ := result
          simp only [hx, hm] at ok
          obtain ⟨order, clean⟩ := ih s' (⟨name, call⟩ :: rev) ok
          refine ⟨?_, ?_⟩
          · simpa [sites, marked, hx] using order
          · simpa [ht] using clean
    · rename_i plain
      cases ha : s.advance t with
      | none => simp [ha] at ok
      | some s' =>
        simp only [ha] at ok
        obtain ⟨order, clean⟩ := ih s' rev ok
        refine ⟨?_, ?_⟩
        · simpa [sites, plain] using order
        · simpa [ht] using clean

theorem sites_length (ts : List String) : (sites ts).length = ts.count "blocks?" := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [sites, List.count_cons]; split <;> simp [ih]

/-- Every accepted token stream is consumed to its end, where all scopes
must be closed. Every marker has exactly one parsed site in source order.
Unsupported effects are excluded even in otherwise opaque expressions. -/
theorem project_exact {ts : List String} {ms : List Mark} (ok : project ts = some ms) :
    sites ts = ms.map (fun m => some m.target) ∧
    ts.count "blocks?" = ms.length ∧
    ∀ t ∈ ts, unsupported t = false := by
  obtain ⟨order, clean⟩ := scan_exact ts {} [] ms ok
  have h : sites ts = ms.map (fun m => some m.target) := by simpa using order.symm
  exact ⟨h, by rw [← sites_length, h, List.length_map], clean⟩

private theorem rows_count (rows : List WaitDecl) :
    (rows.flatMap rowMarks).length = rows.length + (rows.flatMap WaitDecl.calls).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head : (rowMarks row).length = row.calls.length + 1 := by simp [rowMarks]
    rw [List.flatMap_cons, List.length_append, head, ih,
      List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem rows_owned (rows : List WaitDecl) (m : Mark) (h : m ∈ rows.flatMap rowMarks) :
    m.owner ∈ owners (rows.flatMap rowMarks) := by
  obtain ⟨row, hr, hm⟩ := List.mem_flatMap.mp h
  have same : m.owner = row.name := by
    simp [rowMarks] at hm
    rcases hm with rfl | ⟨_, _, rfl⟩ <;> rfl
  rw [same]
  apply List.mem_filterMap.mpr
  exact ⟨⟨row.name, none⟩, List.mem_flatMap.mpr ⟨row, hr, by simp [rowMarks]⟩, rfl⟩

/-- Flattening the grouped result reconstructs all owners and all targets in
the order in which the source walk encountered them, including duplicates. -/
theorem extract_ordered {file : String} {bytes : ByteArray} {rows : List WaitDecl}
    (ok : extract file bytes = some rows) :
    ∃ ts, tokens bytes = some ts ∧ project ts = some (rows.flatMap rowMarks) ∧
      (owners (rows.flatMap rowMarks)).Nodup ∧
      rows = rowsOf file (rows.flatMap rowMarks) := by
  simp only [extract, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨ts, lexed, ms, parsed, rest⟩ := ok
  simp [guard] at rest
  obtain ⟨nodup, ordered, rfl⟩ := rest
  refine ⟨ts, lexed, ?_⟩
  rw [ordered]
  exact ⟨parsed, nodup, rfl⟩

theorem extract_exact {file : String} {bytes : ByteArray} {rows : List WaitDecl}
    (ok : extract file bytes = some rows) :
    ∃ ts ms, tokens bytes = some ts ∧ project ts = some ms ∧
      sites ts = ms.map (fun m => some m.target) ∧
      (∀ t ∈ ts, unsupported t = false) ∧
      (owners ms).Nodup ∧ (∀ m ∈ ms, m.owner ∈ owners ms) ∧
      rows = rowsOf file ms ∧
      ts.count "blocks?" = rows.length + (rows.flatMap WaitDecl.calls).length := by
  obtain ⟨ts, lexed, parsed, nodup, shape⟩ := extract_ordered ok
  obtain ⟨order, count, clean⟩ := project_exact parsed
  exact ⟨ts, rows.flatMap rowMarks, lexed, parsed, order, clean, nodup, rows_owned rows,
    shape, count.trans (rows_count rows)⟩

#print axioms project_exact
#print axioms extract_ordered
#print axioms extract_exact

end Omega.Synchronization.Compiler.Construction
