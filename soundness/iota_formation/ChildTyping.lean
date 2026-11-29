import MethodReduction

namespace Omega.IotaFormation.ChildTyping
open Omega.Dependent
open Omega.IotaFormation.Minor
open Omega.Iota.Assembly
open Omega.IotaHypothesis (Ops canonical)

def ops (levels : Raw → List Level → Except Nat Raw) (under : Raw → Nat → List Raw → Raw) :
    Ops Raw Level := ⟨Raw.app, Raw.lam, Raw.var, shift, levels, under⟩

-- All five inputs are in the context extended by the functional field's
-- local arguments. The prefix already includes parameters, motives and minors.
structure Spines where
  recursor : Raw
  motive : Raw
  field : Raw
  indices : List Raw
  variables : List Raw

def Spines.body (x : Spines) := Raw.app (spine x.recursor x.indices) (spine x.field x.variables)
def Spines.goal (x : Spines) := Raw.app (spine x.motive x.indices) (spine x.field x.variables)

-- Check the shared major domain independently on each of the three spines.
-- The final two equalities specify the return type of the target recursor and
-- the sort returned by the target motive, respectively.
def Spines.Components (x : Spines) (u : Nat) (g : Globals n) (Γ : Ctx n) : Prop :=
  ∃ rec recTy mot motTy fld fldTy ix vs major B Z k l,
    decode g x.recursor = some rec ∧ decode g x.motive = some mot ∧ decode g x.field = some fld ∧
    x.indices.mapM (decode g) = some ix ∧ x.variables.mapM (decode g) = some vs ∧
    HasType u Γ rec recTy ∧ Arguments u Γ recTy ix (.pi major B) ∧
    HasType u Γ mot motTy ∧ Arguments u Γ motTy ix (.pi major Z) ∧
    HasType u Γ fld fldTy ∧ Arguments u Γ fldTy vs major ∧
    plug (vs.foldl Tm.app fld) B = .app (ix.foldl Tm.app mot) (vs.foldl Tm.app fld) ∧
    plug (vs.foldl Tm.app fld) Z = .univ k l

def TypedAt (u : Nat) (g : Globals n) (Γ : Ctx n) (term ty : Raw) : Prop :=
  ∃ t A k l, decode g term = some t ∧ decode g ty = some A ∧
    HasType u Γ t A ∧ HasType u Γ A (.univ k l)

theorem spines_typed {x : Spines} (h : x.Components u g Γ) : TypedAt u g Γ x.body x.goal := by
  obtain ⟨rec,recTy,mot,motTy,fld,fldTy,ix,vs,major,B,Z,k,l,hr,hm,hf,hix,hvs,
          tr,ar,tm,am,tf,af,out,sort⟩ := h
  have hField := decode_spine _ _ _ hf hvs
  have hRec := decode_spine _ _ _ hr hix
  have hMot := decode_spine _ _ _ hm hix
  have majorOk := apply_typed af tf
  refine ⟨_,_,k,l,?_,?_,out ▸ HasType.app (apply_typed ar tr) majorOk,
    sort ▸ HasType.app (apply_typed am tm) majorOk⟩
  · simp [Spines.body,decode,hRec,hField]
  · simp [Spines.goal,decode,hMot,hField]

def LamTel (domains : List Raw) (x : Spines) := domains.foldr Raw.lam x.body

def Local (u : Nat) (g : Globals n) (Γ : Ctx n) (x : Spines) : List Raw → Prop
  | [] => x.Components u g Γ
  | d :: ds => Sorted u g Γ d ∧
      ∀ A, decode g d = some A → Local u (weaken g) (.ext Γ A) x ds

theorem telescope_typed {g : Globals n} {Γ : Ctx n} (ds : List Raw) (x : Spines) (h : Local u g Γ x ds) :
    TypedAt u g Γ (LamTel ds x) (wrap ds x.goal) := by
  induction ds generalizing n with
  | nil => exact spines_typed h
  | cons d ds ih =>
    obtain ⟨sort,tail⟩ := h
    obtain ⟨A,k,l,ha,ta⟩ := sort
    obtain ⟨b,B,k',l',hb,ht,tb,tB⟩ := ih (tail A ha)
    refine ⟨.lam A b,.pi A B,k',.join l l',?_,?_, .lam ta tB tb, .pi ta tB⟩
    · change decode g (.lam d (LamTel ds x)) = _
      simp [decode, ha, hb]
    · change decode g (.pi d (wrap ds x.goal)) = _
      simp [decode, ha, ht]

def binderDomains (under : Raw → Nat → List Raw → Raw) (values : List Raw) (f : RecField)
    (leveled : Raw → Raw) :=
  f.binders.zipIdx.map fun (t,i) => under (leveled t) i values

def spines (under : Raw → Nat → List Raw → Raw) (values : List Raw) (f : RecField)
    (leveled : Raw → Raw) (base field motive : Raw) : Spines :=
  ⟨shift base 0 f.binders.length, motive, shift field 0 f.binders.length,
    f.indices.map (fun t => under (leveled t) f.binders.length values),
    (List.range f.binders.length).reverse.map Raw.var⟩

-- These variables are supplied by the generated telescope itself. Their
-- handles need no global lookup and their types are exactly the context rows.
def localVar (n r : Nat) (i : Fin r) : Fin (n+r) :=
  ⟨i.val, by have h := i.isLt; omega⟩

theorem variables_decode (g : Globals (n+r)) :
    ((List.range r).reverse.map Raw.var).mapM (decode g) =
      some ((List.finRange r).reverse.map (fun i => Tm.var (localVar n r i))) := by
  have vals : (List.finRange r).map Fin.val = List.range r := by
    apply List.ext_getElem <;> simp [List.finRange]
  rw [← vals, ← List.map_reverse, List.map_map]
  generalize (List.finRange r).reverse = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : i.val < n+r := (localVar n r i).isLt
    simp [List.mapM_cons,decode,hi,ih,localVar]

theorem local_variable_typed (Γ : Ctx (n+r)) (i : Fin r) :
    HasType u Γ (.var (localVar n r i)) (Γ.get (localVar n r i)) := .var _

theorem canonical_shape (levels under) (values : List Raw) (f : RecField)
    (leveled : Raw → Raw) (base field motive : Raw) :
    canonical (ops levels under) base field f.binders.length
      ((spines under values f leveled base field motive).indices) (binderDomains under values f leveled) =
    LamTel (binderDomains under values f leveled) (spines under values f leveled base field motive) := rfl

-- The concrete successful level substitutions, field position, and exposed
-- recursor prefix determine all inputs to the local derivations.
def ForChild (levels : Raw → List Level → Except Nat Raw) (under : Raw → Nat → List Raw → Raw)
    (layout : Layout) (args fields : List Raw) (us : List Level)
    (f : RecField) (motive : Raw) (u : Nat) (live : Globals n) (Δ : Ctx n) (expected : Tm n) : Prop :=
  ∀ (h : f.position < fields.length) (leveled : Raw → Raw),
    (∀ x ∈ f.indices ++ f.binders, levels x (us.take layout.levelArity) = .ok (leveled x)) →
    let values := args.take layout.params ++ fields.take f.position
    let ds := binderDomains under values f leveled
    let base := prefixTerm (ops levels under) Raw.global layout args us f.target
    let x := spines under values f leveled base fields[f.position] motive
    Local u live Δ x ds ∧ decode live (wrap ds x.goal) = some expected

theorem canonical_child_typed (localOK : ForChild levels under layout args fields us f motive u live Δ A)
    (success : CanonicalChild (ops levels under) Raw.global layout args fields us (record f) raw) :
    ∃ t, decode live raw = some t ∧ HasType u Δ t A := by
  obtain ⟨h,leveled,ok,shape⟩ := success
  obtain ⟨components,expected⟩ := localOK h leveled ok
  obtain ⟨t,B,_,_,read,domain,typed,_⟩ := telescope_typed _ _ components
  have eq : B = A := Option.some.inj (domain.symm.trans expected)
  subst A
  refine ⟨t,?_,typed⟩
  rw [shape]
  exact read

theorem successful_child_typed (localOK : ForChild levels under layout args fields us f motive u live Δ A)
    (fits : f.binders.length < 2^32)
    (success : child (ops levels under) Raw.global layout args fields us (record f) = some raw) :
    ∃ t, decode live raw = some t ∧ HasType u Δ t A :=
  canonical_child_typed localOK (child_exact _ _ _ _ _ _ _ fits success)

theorem run_child_typed (localOK : ForChild levels under layout args fields us f motive u live Δ A)
    (h : f.position < fields.length) (fits : f.binders.length < 2^32)
    (ok : Omega.IotaHypothesis.run (ops levels under)
      (prefixTerm (ops levels under) Raw.global layout args us f.target)
      (args.take layout.params) fields us layout.levelArity (record f).field h = .ok raw) :
    ∃ t, decode live raw = some t ∧ HasType u Δ t A := by
  apply successful_child_typed localOK fits
  unfold child
  split
  · exact congrArg Except.toOption ok
  · contradiction

-- One cons of the exact obligation consumed by successful_method. Its tail
-- checks the remaining operands after substituting this value into their types.
theorem discharge_demand (declared : decode g dom = some A)
    (localOK : ForChild levels under layout args fields us f motive u live Δ (sub s A))
    (tail : ∀ t, HasType u Δ t (sub s A) →
      Demands u live Δ (weaken g) (Fin.cases t s) rest predicates) :
    Demands u live Δ g s (dom :: rest)
      (CanonicalChild (ops levels under) Raw.global layout args fields us (record f) :: predicates) := by
  refine ⟨A,declared,fun raw ok => ?_⟩
  obtain ⟨t,read,typed⟩ := canonical_child_typed localOK ok
  exact ⟨t,read,typed,tail t typed⟩

-- X : Type, f : X → X, P : X → Type, R : (x : X) → P x.
-- The field f needs one local argument, so the result is λx. R (f x)
-- at the dependent function type (x : X) → P (f x).
private abbrev univ0 : Tm n := .univ .relevant (.lit 0)
def functionalContext : Ctx 4 := .ext
  (.ext (.ext (.ext .empty univ0) (.pi (.var 0) (.var 1))) (.pi (.var 1) univ0))
  (.pi (.var 2) (.app (.var 1) (.var 0)))
def functionalSpines : Spines := ⟨.var 1, .var 2, .var 3, [], [.var 0]⟩

theorem functional_field :
    TypedAt 0 (fun _ _ => none) functionalContext
      (.lam (.var 3) (.app (.var 1) (.app (.var 3) (.var 0))))
      (.pi (.var 3) (.app (.var 2) (.app (.var 3) (.var 0)))) := by
  apply telescope_typed [.var 3] functionalSpines
  refine ⟨⟨.var 3, .relevant, .lit 0, rfl, .var 3⟩, ?_⟩
  intro A hA
  have eq : some (.var 3 : Tm 4) = some A := hA
  cases Option.some.inj eq
  exact ⟨.var 1, .pi (.var 4) (.app (.var 3) (.var 0)), .var 2, .pi (.var 4) univ0,
    .var 3, .pi (.var 4) (.var 5), [], [.var 0], .var 4, .app (.var 3) (.var 0), univ0,
    .relevant, .lit 0, rfl, rfl, rfl, rfl, rfl, .var 1, .nil, .var 2, .nil,
    .var 3, .cons (.var 0) .nil, rfl, rfl⟩

#print axioms spines_typed
#print axioms variables_decode
#print axioms local_variable_typed
#print axioms telescope_typed
#print axioms canonical_shape
#print axioms canonical_child_typed
#print axioms successful_child_typed
#print axioms run_child_typed
#print axioms discharge_demand
#print axioms functional_field
end Omega.IotaFormation.ChildTyping
