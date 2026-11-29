import ChildTyping

namespace Omega.IotaFormation.TypedStep
open Omega.Dependent Omega.Iota.Assembly Omega.IotaFormation.Minor Omega.IotaFormation.ChildTyping

-- Proofs about one operand are accumulated in the order its type was bound.
-- The next obligation is in the context containing the argument just checked.
structure Call where
  instantiateLevels : Raw → List Level → Except Nat Raw
  instantiateUnder : Raw → Nat → List Raw → Raw
  layout : Layout
  args : List Raw
  fields : List Raw
  universes : List Level

def Call.operations (p : Call) := ops p.instantiateLevels p.instantiateUnder
def predicate (p : Call) (f : RecField) :=
  CanonicalChild p.operations Raw.global p.layout p.args p.fields p.universes (record f)
def domain (p : Call) (c nf : Nat) (row : RecField × Nat) :=
  (hypothesisDesc p.layout.mutual c nf row.2 row.1).code

def Recursive (p : Call) (c nf u : Nat) (live : Globals m) (Δ : Ctx m) (g : Globals n)
    (s : Sub n m) : List (RecField × Nat) → Prop
  | [] => True
  | row :: rs => ∃ A motive, decode g (domain p c nf row) = some A ∧
      ForChild p.instantiateLevels p.instantiateUnder p.layout p.args p.fields p.universes row.1
        motive u live Δ (sub s A) ∧
      ∀ t, HasType u Δ t (sub s A) →
        Recursive p c nf u live Δ (weaken g) (Fin.cases t s) rs

theorem recursive_demands {n : Nat} {g : Globals n} {s : Sub n m}
    (rows : List (RecField × Nat)) (h : Recursive p c nf u live Δ g s rows) :
    Demands u live Δ g s (rows.map (domain p c nf)) (rows.map fun row => predicate p row.1) := by
  induction rows generalizing n with
  | nil => trivial
  | cons row rs ih =>
    obtain ⟨A,motive,dom,localOK,tail⟩ := h
    exact discharge_demand dom localOK (fun t ht => ih (tail t ht))

def Operands (p : Call) (c nf u : Nat) (live : Globals m) (Δ : Ctx m)
    (rows : List (RecField × Nat)) (g : Globals n) (s : Sub n m) : List Raw → List Raw → Prop
  | [], [] => Recursive p c nf u live Δ g s rows
  | d::ds, r::rs => ∃ A t, decode g d = some A ∧ decode live r = some t ∧
      HasType u Δ t (sub s A) ∧ Operands p c nf u live Δ rows (weaken g) (Fin.cases t s) ds rs
  | _, _ => False

theorem operand_demands {n : Nat} {g : Globals n} {s : Sub n m} (ds vs : List Raw)
    (rows : List (RecField × Nat)) (h : Operands p c nf u live Δ rows g s ds vs) :
    Demands u live Δ g s (ds ++ rows.map (domain p c nf))
      (vs.map exactly ++ rows.map fun row => predicate p row.1) := by
  induction ds generalizing n vs with
  | nil => cases vs with
    | nil => exact recursive_demands rows h
    | cons => contradiction
  | cons d ds ih => cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨A,t,rd,rv,ty,more⟩ := h
      exact ⟨A,rd,fun raw eq => ⟨t,eq ▸ rv,ty,ih vs more⟩⟩

-- Starting from the generated method and the local source-field obligations,
-- any successful reduction yields an inhabitant of the instantiated result.
theorem typed_step (p : Call) (ctor : Ctor) (c : Nat) (within : c < p.layout.minors)
    (identityLevels : List Level) (rules : List (List (Record Raw)))
    (atRule : rules[c]? = some (ctor.recs.map record))
    (fits : ∀ f ∈ ctor.recs, f.binders.length < 2^32)
    (atMethod : p.args[p.layout.params+p.layout.mutual+c]? = some method)
    (decl : decode g (generated p.layout.base p.layout.mutual p.layout.params c identityLevels ctor) = some T)
    (read : decode live method = some fn) (typed : HasType u Δ fn (sub s T))
    (components : Operands p c ctor.fields.length u live Δ ctor.recs.zipIdx g s
      (fieldDomains p.layout.mutual c ctor) p.fields)
    (ok : reduce p.operations Raw.global p.layout p.args p.fields p.universes rules c = some out) :
    ∃ hs xs C t, (ctor.recs.map record).mapM (child p.operations Raw.global p.layout p.args p.fields p.universes) = some hs ∧
      (p.fields++hs).mapM (decode live) = some xs ∧ decode live out = some t ∧
      Supplies u Δ g s (fieldDomains p.layout.mutual c ctor ++ (hypotheses p.layout.mutual c ctor).map Description.code)
        (finalGoal p.layout.base p.layout.mutual p.layout.params c identityLevels ctor).code xs C ∧
      HasType u Δ t C := by
  apply successful_method p.operations rfl _ _ _ within _ _ _ _ _ atRule fits atMethod decl read typed _ ok
  have h := operand_demands _ _ _ components
  have zip : (ctor.recs.zipIdx.map fun row => predicate p row.1) = ctor.recs.map (predicate p) := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map (predicate p)) (List.zipIdx_map_fst 0 ctor.recs)
  rw [zip] at h
  have domEq : (hypotheses p.layout.mutual c ctor).map Description.code =
      ctor.recs.zipIdx.map (domain p c ctor.fields.length) := by
    unfold hypotheses
    rw [List.map_map]
    apply congrArg (fun f => List.map f ctor.recs.zipIdx)
    funext ⟨f,q⟩
    rfl
  rw [domEq]
  exact h

#print axioms recursive_demands
#print axioms operand_demands
#print axioms typed_step
end Omega.IotaFormation.TypedStep
