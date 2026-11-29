import Dependent

namespace Omega.IotaFormation.Minor
open Omega.Dependent

-- Constants are interpreted by their declaration and their entire universe
-- vector. A global can denote an open term in the ambient signature context.
inductive Raw where
  | var (i : Nat) | global (decl : Nat) (levels : List Level)
  | univ (k : Kind) (l : Level)
  | app (f a : Raw) | pi (dom body : Raw) | lam (dom body : Raw)

abbrev Globals (n : Nat) := Nat → List Level → Option (Tm n)
def weaken (g : Globals n) : Globals (n+1) := fun d ls => (g d ls).map wk

def decode (g : Globals n) : Raw → Option (Tm n)
  | .var i => if h : i < n then some (.var ⟨i,h⟩) else none
  | .global d ls => g d ls
  | .univ k l => some (.univ k l)
  | .app f a => return .app (← decode g f) (← decode g a)
  | .pi A B => return .pi (← decode g A) (← decode (weaken g) B)
  | .lam A b => return .lam (← decode g A) (← decode (weaken g) b)

def spine (f : Raw) (xs : List Raw) := xs.foldl Raw.app f
def wrap (ds : List Raw) (b : Raw) := ds.foldr Raw.pi b

def shift (t : Raw) (cut amount : Nat) : Raw := match t with
  | .var i => .var (if i < cut then i else i+amount)
  | .global d ls => .global d ls
  | .univ k l => .univ k l
  | .app f a => .app (shift f cut amount) (shift a cut amount)
  | .pi A B => .pi (shift A cut amount) (shift B (cut+1) amount)
  | .lam A b => .lam (shift A cut amount) (shift b (cut+1) amount)

theorem decode_spine (g : Globals n) (f : Raw) (xs : List Raw) (h : decode g f = some t)
    (args : xs.mapM (decode g) = some as) : decode g (spine f xs) = some (as.foldl Tm.app t) := by
  induction xs generalizing f as t with
  | nil => cases Option.some.inj args; exact h
  | cons x tail ih =>
    rw [List.mapM_cons] at args
    cases hx : decode g x with
    | none => simp [hx] at args
    | some a =>
      cases hs : tail.mapM (decode g) with
      | none => simp [hx,hs] at args
      | some rest =>
        simp [hx,hs] at args
        subst as
        exact ih (t := .app t a) (as := rest) (.app f x) (by simp [decode,h,hx]) hs

-- Every supplied operand is checked at the current domain. Plugging it into
-- the codomain changes the type expected of the next operand.
inductive Arguments (u : Nat) (Γ : Ctx n) : Tm n → List (Tm n) → Tm n → Prop where
  | nil : Arguments u Γ A [] A
  | cons : HasType u Γ a A → Arguments u Γ (plug a B) rest C →
      Arguments u Γ (.pi A B) (a :: rest) C

theorem apply_typed (args : Arguments u Γ A xs B) (head : HasType u Γ f A) :
    HasType u Γ (xs.foldl Tm.app f) B := by
  induction args generalizing f with
  | nil => exact head
  | cons h _ ih => exact ih (.app head h)

-- Both ends of a constructor method are motive applications. The major is
-- either the constructed value at its output indices or a recursive field
-- applied to its own arguments at that child's indices.
structure Goal where
  motive : Raw
  indices : List Raw
  majorHead : Raw
  majorArgs : List Raw

def Goal.code (x : Goal) := Raw.app (spine x.motive x.indices) (spine x.majorHead x.majorArgs)

def Goal.Components (x : Goal) (u : Nat) (g : Globals n) (Γ : Ctx n) : Prop :=
  ∃ p pTy ix f fTy xs A B k l,
    decode g x.motive = some p ∧ x.indices.mapM (decode g) = some ix ∧
    decode g x.majorHead = some f ∧ x.majorArgs.mapM (decode g) = some xs ∧
    HasType u Γ p pTy ∧ Arguments u Γ pTy ix (.pi A B) ∧
    HasType u Γ f fTy ∧ Arguments u Γ fTy xs A ∧
    plug (xs.foldl Tm.app f) B = .univ k l

def Sorted (u : Nat) (g : Globals n) (Γ : Ctx n) (raw : Raw) : Prop :=
  ∃ t k l, decode g raw = some t ∧ HasType u Γ t (.univ k l)

theorem goal_formed (x : Goal) (valid : x.Components u g Γ) : Sorted u g Γ x.code := by
  obtain ⟨p,pTy,ix,f,fTy,xs,A,B,k,l,hp,hi,hf,hs,tP,tI,tF,tS,hSort⟩ := valid
  refine ⟨_,k,l,?_,hSort ▸ HasType.app (apply_typed tI tP) (apply_typed tS tF)⟩
  simp [Goal.code, decode, decode_spine _ _ _ hp hi, decode_spine _ _ _ hf hs]

inductive Description where
  | field (ty : Raw) | goal (x : Goal) | bind (domain body : Description)

def Description.code : Description → Raw
  | .field ty => ty
  | .goal x => x.code
  | .bind a b => .pi a.code b.code

def Description.Requires (u : Nat) (g : Globals n) (Γ : Ctx n) : Description → Prop
  | .field ty => Sorted u g Γ ty
  | .goal x => x.Components u g Γ
  | .bind a b => a.Requires u g Γ ∧
      ∀ A, decode g a.code = some A → b.Requires u (weaken g) (.ext Γ A)

theorem description_formed {n : Nat} {g : Globals n} {Γ : Ctx n} (d : Description)
    (h : d.Requires u g Γ) : Sorted u g Γ d.code := by
  induction d generalizing n with
  | field => exact h
  | goal => exact goal_formed _ h
  | bind a b ia ib =>
    obtain ⟨A,_,_,ha,da⟩ := ia h.1
    obtain ⟨B,_,_,hb,db⟩ := ib (h.2 A ha)
    exact ⟨_,_,_,by simp [Description.code,decode,ha,hb], .pi da db⟩

def binds (xs : List Description) (result : Description) := xs.foldr Description.bind result

theorem binds_code (xs : List Description) (result : Description) :
    (binds xs result).code = wrap (xs.map Description.code) result.code := by
  induction xs with
  | nil => rfl
  | cons x tail ih => exact congrArg (Raw.pi x.code) ih

-- Specializing an open codomain under a previously supplied environment and
-- then plugging the newest operand equals extending that environment once.
theorem plug_under (s : Sub n m) (a : Tm m) (B : Tm (n+1)) :
    plug a (sub (upS s) B) = sub (Fin.cases a s) B := by
  rw [plug,sub_sub]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => plug_wk a (s j)) i

-- The relation follows each raw binder at its own depth. At the terminal
-- type it records the simultaneous substitution of all supplied arguments.
inductive Supplies (u : Nat) (Δ : Ctx m) : {n : Nat} → Globals n → Sub n m →
    List Raw → Raw → List (Tm m) → Tm m → Prop where
  | done (body : decode g b = some B) : Supplies u Δ g s [] b [] (sub s B)
  | next (dom : decode g r = some A) (arg : HasType u Δ a (sub s A))
      (rest : Supplies u Δ (weaken g) (Fin.cases a s) rs b xs C) :
      Supplies u Δ g s (r :: rs) b (a :: xs) C

theorem specialize (checked : Supplies u Δ g s rs b xs C)
    (decl : decode g (wrap rs b) = some T) (head : HasType u Δ f (sub s T)) :
    HasType u Δ (xs.foldl Tm.app f) C := by
  induction checked generalizing f with
  | done body => rw [← Option.some.inj (decl.symm.trans body)] ; exact head
  | @next n g r A a s rs b xs C dom arg rest ih =>
    change decode g (.pi r (wrap rs b)) = some T at decl
    cases hb : decode (weaken g) (wrap rs b) with
    | none => simp [decode,dom,hb] at decl
    | some B =>
      have eq : Tm.pi A B = T := by
        apply Option.some.inj
        simpa [decode,dom,hb] using decl
      subst T
      exact ih hb ((plug_under s a B) ▸ HasType.app head arg)

#print axioms goal_formed
#print axioms description_formed
#print axioms specialize
end Omega.IotaFormation.Minor
