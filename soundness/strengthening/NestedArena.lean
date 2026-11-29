import ArenaGrants

namespace Omega.Strengthening.ArenaGrants.Example
open Omega.Closure

-- The type of definition 4 uses the family F under a binder. Its body
-- applies the opaque function k under a lambda. The witness applies 4 to a.
private def terms : List (TermRow Nat) :=
  [.sort 0,                 -- 0: Type 0
   .constant 0,             -- 1: A
   .constant 1,             -- 2: a
   .constant 2,             -- 3: F
   .constant 3,             -- 4: k
   .constant 4,             -- 5: definition g
   .variable 0,             -- 6: locally bound x
   .pi 1 0,                 -- 7: A → Type
   .apply 3 6,              -- 8: F x
   .pi 1 8,                 -- 9: Π x:A, F x
   .apply 4 6,              -- 10: k x
   .lambda 1 10,            -- 11: λ x:A, k x
   .apply 5 2,              -- 12: g a
   .apply 3 2]              -- 13: F a

private def declarations : List (DeclRow Nat) :=
  [⟨0,none⟩, ⟨1,none⟩, ⟨7,none⟩, ⟨9,none⟩, ⟨9,some 11⟩, ⟨0,none⟩]

def get (h : Nat) := terms[h]?.getD (.sort 77)
def rows (i : Nat) := declarations[i]?
private def wanted := heapRoots [] 12 13
private def used := ((walk (next get rows) 80 [] wanted).map (fun observed =>
  (observed.val.filterMap (onlyOpaque rows)).mergeSort)).getD []

#guard used == [0,1,2,3]

private def familyTy : Tm 0 := .pi (.const 0) (.univ 0)
private def functionTy : Tm 0 := .pi (.const 0) (.app (.const 2) (.var 0))
private def body : Tm 0 := .lam (.const 0) (.app (.const 3) (.var 0))
def signature : Sig
  | 0 | 5 => some ⟨.univ 0,none⟩
  | 1 => some ⟨.const 0,none⟩
  | 2 => some ⟨familyTy,none⟩
  | 3 => some ⟨functionTy,none⟩
  | 4 => some ⟨functionTy,some body⟩
  | _ => none

private theorem checked (h : Synth s Γ t A) : Checks s Γ t A := ⟨A,h,A,.refl,.refl⟩
private theorem typeA (h : s 0 = some ⟨.univ 0,none⟩) : Synth s Γ (.const 0) (.univ 0) :=
  .const (D:=⟨.univ 0,none⟩) h
private theorem family (s : Sig) (h : s 0 = some ⟨.univ 0,none⟩) :
    Synth s .empty familyTy (.univ 1) :=
  .pi (typeA h) .refl (.sort (l:=0)) .refl
private theorem dependent (h : s 0 = some ⟨.univ 0,none⟩)
    (f : s 2 = some ⟨familyTy,none⟩) : Synth s .empty functionTy (.univ 0) :=
  .pi (typeA h) .refl
    (.app (.const (D:=⟨familyTy,none⟩) f) .refl (.var 0) ⟨_,.refl,.refl⟩) .refl

theorem formed : GoodSig signature := by
  intro i d hit
  match i with
  | 0 | 5 =>
    simp [signature] at hit; subst d
    exact ⟨⟨1,checked .sort⟩,by simp⟩
  | 1 =>
    simp [signature] at hit; subst d
    exact ⟨⟨0,checked (typeA rfl)⟩,by simp⟩
  | 2 =>
    simp [signature] at hit; subst d
    exact ⟨⟨1,checked (family _ rfl)⟩,by simp⟩
  | 3 =>
    simp [signature] at hit; subst d
    exact ⟨⟨0,checked (dependent rfl rfl)⟩,by simp⟩
  | 4 =>
    simp [signature] at hit; subst d
    refine ⟨⟨0,checked (dependent rfl rfl)⟩,?_⟩
    rintro b eq; cases eq
    exact checked (.lam (typeA rfl) .refl
      (.app (.const (i:=3) (D:=⟨functionTy,none⟩) rfl) .refl (.var 0) ⟨_,.refl,.refl⟩))
  | _ + 6 => simp [signature] at hit

def witness : Tm 0 := .app (.const 4) (.const 1)
def expected : Tm 0 := .app (.const 2) (.const 1)
theorem typed : Checks signature .empty witness expected :=
  checked (.app (.const (i:=4) (D:=⟨functionTy,some body⟩) rfl) .refl
    (.const (i:=1) (D:=⟨.const 0,none⟩) rfl) ⟨_,.refl,.refl⟩)

theorem physical : RowsAgree get rows signature := by
  intro i
  match i with
  | 0 | 5 => exact ⟨.sort rfl, trivial⟩
  | 1 => exact ⟨.const rfl, trivial⟩
  | 2 => exact ⟨.pi rfl (.const rfl) (.sort rfl), trivial⟩
  | 3 => exact ⟨.pi rfl (.const rfl) (.app rfl (.const rfl) (.var 0 rfl)), trivial⟩
  | 4 => exact ⟨.pi rfl (.const rfl) (.app rfl (.const rfl) (.var 0 rfl)),
                .lam rfl (.const rfl) (.app rfl (.const rfl) (.var 0 rfl))⟩
  | _ + 6 => trivial

theorem run_checked : ∃ out, Run (next get rows) [] wanted out ∧
    (out.filterMap (onlyOpaque rows)).all ([0,1,2,3] : List Nat).contains = true := by
  refine ⟨?out,?run,?permits⟩
  case run => repeat first | exact Run.stop _ | (apply Run.skip; · decide) | apply Run.visit
  case permits => decide

theorem goal_formed : Checks signature .empty expected (.univ 0) :=
  checked (.app (.const (i:=2) (D:=⟨familyTy,none⟩) rfl) .refl
    (.const (i:=1) (D:=⟨.const 0,none⟩) rfl) ⟨_,.refl,.refl⟩)

theorem bounded : ∀ i d, signature i = some d → i < 6 := by
  intro i d h
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => simp [signature] at h

theorem ordinary_request :
    ∃ q, GoodSig q ∧ GoodCtx q .empty ∧ Checks q .empty witness expected ∧
      (∀ i d, q i = some d → d.body = none → i ∈ [0,1,2,3]) := by
  obtain ⟨_,done,permits⟩ := run_checked
  exact grants_preserve_judgment (handles:=[]) formed .empty typed physical .nil
    (.app rfl (.const rfl) (.const rfl)) (.app rfl (.const rfl) (.const rfl))
    (completed_report done) permits

#print axioms ordinary_request

private def op : TermRow Nat → String
  | .variable i => s!"var {i}"
  | .sort l => s!"sort {l}"
  | .constant i => s!"constant {i}"
  | .pi a b => s!"pi {a} {b}"
  | .lambda a b => s!"lambda {a} {b}"
  | .apply a b => s!"apply {a} {b}"

-- Rust reads the very rows whose graph Lean traverses and builds the
-- certificate twice, with different physical handles for the caller's copy.
#eval do
  for t in terms do IO.println s!"fixture term {op t}"
  for d in declarations do
    let body := (d.body.map toString).getD "-"
    IO.println s!"fixture declaration {d.type} {body}"
  IO.println "fixture judgment 12 13"
  IO.println ("fixture grants " ++ String.intercalate " " (used.map toString))


end Omega.Strengthening.ArenaGrants.Example
