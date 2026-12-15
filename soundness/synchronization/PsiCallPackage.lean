import PsiCallSource
import PsiCallIsolation

namespace Omega.Synchronization.Compiler.CallPackage
open CallSource

-- The build selects main in the root product file. The same binding may
-- also be supplied for the other hosted targets of a portable package.
structure Bundle where
  build : ByteArray
  files : List (String × ByteArray)

private def header : List String :=
  ["use","main",".","omg","as","app",";","machine","build","(","builder",":","@",
   "mutable","BuildPlan",")","{","builder",".","product","=","BuildProduct","::",
   "Application","{","name",":"]

private def platforms :=
  ["windows_x86_64","windows_arm64","linux_x86_64","linux_arm64",
   "macos_arm64","macos_x86_64","wasm32_wasi"]

def buildTokens (product : String) (targets : List String) : List String :=
  header ++ [product, "}", ";"] ++ (targets.flatMap fun t =>
    ["Build","::","bind","(","builder",",",t,"::","ProgramEntry",",",
     "|","app","|","::","main",")",";"]) ++ ["}"]

def checkBuild (src : ByteArray) : Bool :=
  match tokens src with
  | none => false
  | some ts =>
    let product := ts[header.length]?.getD ""
    product.startsWith "\"" && product.endsWith "\"" &&
      identifier ((product.drop 1).dropEnd 1).toString &&
      [platforms, ["linux_x86_64"]].any fun targets =>
        decide (ts = buildTokens product targets)

theorem build_exact {src} (ok : checkBuild src = true) :
    ∃ product targets, "linux_x86_64" ∈ targets ∧ targets.Nodup ∧
      tokens src = some (buildTokens product targets) := by
  unfold checkBuild at ok
  split at ok
  · contradiction
  next ts read =>
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
    obtain ⟨targets, mem, eq⟩ := ok.2
    refine ⟨_, targets, ?_, ?_, read.trans (congrArg some eq)⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      rcases mem with rfl | rfl <;> decide

abbrev Package := List (String × File)
abbrev Label := String × String

structure Definition where
  path : String
  imports : List Import
  decl : Decl

def definitions (fs : Package) : List Definition :=
  fs.flatMap fun (path, file) => file.decls.map (⟨path, file.imports, ·⟩)

def label (d : Definition) : Label := (d.path, d.decl.name)

-- Fixed numbering, independent of the compiler proposal. Reject a
-- renumbering or a dropped definition even if its effect rows agree.
def number (names : List Label) (name : Label) := names.idxOf name + 1

def covered (fs : Package) : Bool :=
  let paths := fs.map Prod.fst
  let names := (definitions fs).map label
  decide (paths.Nodup ∧ "build.omg" ∉ paths ∧ paths.tail.Pairwise (· < ·) ∧
    names.Nodup ∧ names.head? = some ("main.omg", "main")) &&
    fs.all fun (_, f) => !f.decls.isEmpty &&
      decide (f.imports.map Import.alias).Nodup &&
      f.imports.all fun i => paths.contains i.path

private def lookup (d : Definition) (c : Call) : Option String :=
  match c.qualifier with
    | none => some d.path
    | some a => (d.imports.find? (·.alias == a)).map Import.path

def resolve (names : List Label) (d : Definition) (c : Call) : Option Nat := do
  let owner ← lookup d c
  guard ((owner, c.name) ∈ names)
  return number names (owner, c.name)

def Binds (names : List Label) (d : Definition) (c : Call) (id : Nat) : Prop :=
  ∃ owner, (match c.qualifier with
    | none => owner = d.path
    | some a => ∃ i ∈ d.imports, i.alias = a ∧ i.path = owner) ∧
    0 < id ∧ names[id-1]? = some (owner, c.name)

theorem resolves {names d c id} (ok : resolve names d c = some id) :
    Binds names d c id := by
  obtain ⟨owner, found, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, valid, same⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj same
  refine ⟨owner, ?_, Nat.succ_pos _, ?_⟩
  · unfold lookup at found
    cases h : c.qualifier with
    | none => simpa [h] using found.symm
    | some a =>
      simp only [h, Option.map_eq_some_iff] at found
      obtain ⟨i, pos, path⟩ := found
      have sameAlias := List.find?_some pos
      exact ⟨i, List.mem_of_find?_eq_some pos, beq_iff_eq.mp sameAlias, path⟩
  · have mem : (owner, c.name) ∈ names := by simpa [guard, failure] using valid
    unfold number
    rw [Nat.add_sub_cancel]
    have bound := List.idxOf_lt_length_iff.mpr mem
    exact List.getElem?_eq_some_iff.mpr ⟨bound, List.getElem_idxOf bound⟩

private def read (input : String × ByteArray) : Option (String × File) :=
  (parse input.2).map (input.1, ·)

private def row (names : List Label) (d : Definition) : Option (Nat × List Nat) :=
  (d.decl.calls.mapM (resolve names d)).map (number names (label d), ·)

def extract (src : Bundle) : Option CallIsolation.Graph := do
  guard (checkBuild src.build)
  let fs ← src.files.mapM read
  guard (covered fs)
  let ds := definitions fs
  ds.mapM (row (ds.map label))

-- Length and ordinal agreement. Repetitions cannot be collapsed to a set.
def Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => R x y ∧ Aligned R xs ys
  | _, _ => False

private theorem aligned {α β : Type} {f : α → Option β} {R : α → β → Prop}
    {xs : List α} {ys : List β} (ok : xs.mapM f = some ys)
    (each : ∀ x y, f x = some y → R x y) : Aligned R xs ys := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; trivial
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, a, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, b, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    exact ⟨each x y a, ih b⟩

def Projects (src : Bundle) (g : CallIsolation.Graph) : Prop :=
  checkBuild src.build = true ∧ ∃ fs : Package,
    Aligned (fun input p => input.1 = p.1 ∧ parse input.2 = some p.2 ∧
      tokens input.2 = some (render p.2)) src.files fs ∧
    covered fs = true ∧
    let ds := definitions fs
    let names := ds.map label
    Aligned (fun d r => r.1 = number names (label d) ∧
      Aligned (Binds names d) d.decl.calls r.2) ds g

theorem complete {src g} (ok : extract src = some g) : Projects src g := by
  obtain ⟨_, build, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fs, parsed, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, coveredFiles, graph⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨by simpa [guard, failure] using build, fs, aligned parsed ?_,
    by simpa [guard, failure] using coveredFiles, aligned graph ?_⟩
  · intro src file h
    obtain ⟨f, accepted, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, accepted, parse_exact accepted⟩
  · intro d record h
    obtain ⟨calls, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, aligned found fun _ _ success => resolves success⟩

#print axioms build_exact
#print axioms resolves
#print axioms complete

end Omega.Synchronization.Compiler.CallPackage
