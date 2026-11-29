import Declared
import ParamAgreement
import Selection

namespace Omega.IndexTyping.FamilyExposure
open Omega.Dependent
open Omega.IndexTyping.Preservation (WhStep Root)

/-- The root beta conversion justified by the original calculus. -/
theorem typed_root (domain : HasType u Γ D (.univ kd i))
    (family : HasType u (.ext Γ D) b (.univ kc j)) (arg : HasType u Γ a D) :
    Cast u Γ (.app (.lam D b) a) (plug a b) := .down domain family arg

theorem sorted_exposure (sorted : Context.Sorted u Γ T)
    (run : Head.run fuel T [] = some (.pi A B,left)) :
    Context.Sorted u Γ A ∧ Context.Sorted u (.ext Γ A) B ∧ ParamAgreement.Beta T (.pi A B) := by
  obtain ⟨k,l,typed⟩ := sorted
  obtain ⟨domain,body⟩ := Context.pi_parts ⟨k,l,Head.normalized_typed run typed⟩
  exact ⟨domain,body,ParamAgreement.run_compatible run⟩

private theorem root_path (h : Preservation.Steps Root a b) : Preservation.Steps WhStep a b := by
  induction h with
  | refl => exact .refl _
  | next step _ ih => cases step; exact .next .beta ih

private theorem counted_path (h : Head.Reductions k a b) : Preservation.Steps WhStep a b := by
  induction h with
  | done => exact .refl _
  | step first _ ih => exact .next first ih

private theorem ends_equal {a b c : Tm n} (ab : Preservation.Steps WhStep a b)
    (ac : Preservation.Steps WhStep a c) (hb : ∀ x, ¬WhStep b x) (hc : ∀ x, ¬WhStep c x) : b=c := by
  induction ab with
  | refl =>
    cases ac with
    | refl => rfl
    | next first _ => exact False.elim (hb _ first)
  | next first _ ih =>
    cases ac with
    | refl => exact False.elim (hc _ first)
    | next second tail =>
      have eq := Preservation.wh_deterministic first second
      cases eq
      exact ih tail hb

/-- A typed application supplies a cast to a Pi. The observed Pi must be
    that very Pi, since both paths terminate at a weak-head normal form. -/
theorem observed_cast (known : Cast u Γ T (.pi D C)) (run : Head.run fuel T [] = some (.pi A B,left)) :
    (.pi D C : Tm _) = .pi A B := by
  have byCast := root_path ((Preservation.reaches_pi known.root_eq).mpr (.refl _))
  have byRun := counted_path (Head.budget_and_steps _ _ _ run).2
  exact ends_equal byCast byRun (fun _ step => by cases step) (fun _ step => by cases step)

theorem checked_layer (checked : Steps u Γ T (x::xs) R) (run : Head.run fuel T [] = some (.pi A B,left)) :
    Cast u Γ T (.pi A B) ∧ HasType u Γ x A ∧ Steps u Γ (plug x B) xs R := by
  cases checked with
  | cons known arg tail =>
    cases observed_cast known run
    exact ⟨known,arg,tail⟩

-- The evaluator exposes the current type, then the actual next argument is
-- plugged into the exact returned codomain. Fuel belongs to each observation.
inductive Observations : Tm n → List (Tm n) → Tm n → Type where
  | nil : Observations T [] T
  | pi (observed : Head.run fuel T [] = some (.pi A B,left))
      (next : Observations (plug a B) xs E) : Observations T (a::xs) E

def Observations.Typed (u : Nat) (Γ : Ctx n) : {T E : Tm n} → {xs : List (Tm n)} →
    Observations T xs E → Prop
  | _,_,_,.nil => True
  | _,_,_,.pi (A := A) (a := a) _ next => HasType u Γ a A ∧ next.Typed u Γ

/-- Evaluate the declared telescope in order. A failure to expose a Pi or
    an exhausted budget stops the traversal before the requested index. -/
def expose (fuel : Nat) (T : Tm n) : List (Tm n) → Option (Tm n × Nat)
  | [] => some (T,fuel)
  | a::xs => do
    let (.pi _ B,left) ← Head.run fuel T [] | none
    expose left (plug a B) xs

theorem exposed_prefix {T P : Tm n} (xs : List (Tm n))
    (ok : expose fuel T xs = some (P,left)) : Nonempty (Observations T xs P) := by
  induction xs generalizing T fuel with
  | nil =>
    simp [expose] at ok
    exact ok.1 ▸ ⟨.nil⟩
  | cons a xs ih =>
    cases run : Head.run fuel T [] with
    | none => simp [expose,run] at ok
    | some pair =>
      obtain ⟨h,remain⟩ := pair
      cases h with
      | pi A B =>
        obtain ⟨more⟩ := ih (by simpa [expose,run] using ok)
        exact ⟨.pi run more⟩
      | var | univ | app | lam => simp [expose,run] at ok

theorem recover_observed {xs ys : List (Tm n)} (obs : Observations T xs E) (checked : Steps u Γ T (xs++ys) R) :
    obs.Typed u Γ ∧ Nonempty (Declared.Exposures u Γ T xs E) ∧ Steps u Γ T xs E ∧ Steps u Γ E ys R := by
  induction obs with
  | nil => exact ⟨trivial,⟨.nil⟩,.nil .refl,checked⟩
  | pi observed next ih =>
    obtain ⟨known,arg,tail⟩ := checked_layer checked observed
    obtain ⟨typed,⟨casts⟩,checkedPrefix,rest⟩ := ih tail
    exact ⟨⟨arg,typed⟩,⟨.pi known casts⟩,.cons known arg checkedPrefix,rest⟩

/-- Recover a declared index's type directly from an accepted variable-headed
    spine and a sequence of evaluations of the declared family telescope. -/
theorem observed_index {params indices : List (Tm n)} (f : Fin n)
    (accepted : HasType u Γ ((params++indices).foldl Tm.app (.var f)) R)
    (j : Nat) (inside : j<indices.length)
    (earlier : Observations (Γ.get f) (params++indices.take j) P)
    (next : Head.run fuel P [] = some (.pi A B,left)) :
    HasType u Γ indices[j] A ∧
    HasType u Γ (.app ((params++indices.take j).foldl Tm.app (.var f)) indices[j]) (plug indices[j] B) := by
  have steps := Declared.variable_steps f accepted
  have split : params++indices = (params++indices.take j)++indices[j]::indices.drop (j+1) := by
    simp [List.getElem_cons_drop, List.take_append_drop]
  rw [split] at steps
  obtain ⟨_,_,prefixSteps,tail⟩ := recover_observed earlier steps
  obtain ⟨known,arg,_⟩ := checked_layer tail next
  exact ⟨arg,.app (known.apply (prefixSteps.apply (.var f))) arg⟩

open Omega.IndexTyping.Cursor Omega.IndexTyping.Selection in
theorem parsed_observed_index {row : Row n} {r : Stored row.scope} {shared : Shared n}
    {Γ : Ctx n} {t : Tm n} {P : Tm row.scope} {B : Tm (row.scope+1)}
    (typed : Context.Sorted u Γ t) (sound : ParameterEvidence u ops)
    (parsed : scanBudget ops limit shared Γ t fuel = some (row,left))
    (family : Fin row.scope) (selectHead : select family shared.count ni row.fieldCount left row.head = some r)
    (fits : row.fieldCount+shared.count ≤ 2^32) (j : Nat) (inside : j < r.indices.length)
    (ambient : Sub m row.scope) (D : Tm (m+r.parameters.length+j))
    (earlier : expose prefixFuel ((row.context Γ).get family) (r.parameters ++ r.indices.take j) = some (P,layerFuel))
    (next : Head.run layerFuel P [] =
      some (.pi (sub (ParamAgreement.prefixEnv ambient (fun i => r.parameters[i]) (priorAt r j inside)) D) B,remaining)) :
    ∃ scope : row.fieldCount+r.parameters.length ≤ row.scope,
      ParamAgreement.TypedModulo u (row.context Γ) r.indices[j]
        (sub (ParamAgreement.prefixEnv ambient (ParamAgreement.parameter row.fieldCount scope) (priorAt r j inside)) D) := by
  obtain ⟨count,_,facts,_⟩ := parsed_selection typed sound parsed family selectHead fits
  have scope : row.fieldCount+r.parameters.length ≤ row.scope := by
    rw [facts.paramCount,←count,row.scope_counts]
    omega
  obtain ⟨_,_,sortedHead⟩ := row.end_sorted (cursor_budget_typed _ sound _ _ _ _ typed parsed).1
  rw [←facts.term] at sortedHead
  obtain ⟨observations⟩ := exposed_prefix _ earlier
  obtain ⟨arg,_⟩ := observed_index family sortedHead j inside observations next
  exact ⟨scope,ParamAgreement.typed_canonical_index ambient (fun i => r.parameters[i]) (priorAt r j inside)
    row.fieldCount scope (facts.parameter_runs scope) 0 D (row.context Γ) r.indices[j] arg⟩

namespace Example
private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev V : Tm n := .univ .relevant (.next (.lit 0))
private abbrev piSort : Tm n := .univ .relevant (.join (.next (.lit 0)) (.next (.lit 0)))
private abbrev productTy : Tm n := .pi U U
private abbrev generator : Tm n := .lam V (.lam V productTy)
private abbrev hidden : Tm n := .app (.app generator U) U

private theorem product_sorted (Γ : Ctx n) : HasType 0 Γ productTy piSort :=
  .pi (.sort trivial) (.sort trivial)
private theorem returns_function (Γ : Ctx n) : HasType 0 Γ generator (.pi V (.pi V piSort)) :=
  .lam (.sort trivial) (.pi (.sort trivial) (.sort ⟨trivial,trivial⟩))
    (.lam (.sort trivial) (.sort ⟨trivial,trivial⟩) (product_sorted _))

-- The two applications are essential. A weak-head step in the first
-- application's function is needed before the outer beta can fire.
theorem sorted_head_without_cast :
    Context.Sorted 0 .empty hidden ∧ Head.run 2 (hidden : Tm 0) [] = some (productTy,0) ∧
    ParamAgreement.Beta (hidden : Tm 0) productTy ∧ ¬Cast 0 .empty hidden productTy := by
  have op : HasType 0 .empty (.app generator U) (.pi V piSort) :=
    HasType.app (returns_function _) (.sort trivial)
  have sorted : HasType 0 .empty hidden piSort := HasType.app op (.sort trivial)
  have observed : Head.run 2 (hidden : Tm 0) [] = some (productTy,0) := rfl
  refine ⟨⟨_,_,sorted⟩,observed,ParamAgreement.run_compatible observed,?_⟩
  intro cast
  have path := (Preservation.reaches_pi cast.root_eq).mpr (.refl _)
  cases path with
  | next first _ => cases first

private abbrev oneLayer : Tm n := .app (.lam V productTy) U
private abbrev twoLayers : Tm n := .app (.lam V (.pi U oneLayer)) U
private abbrev familyCtx : Ctx 3 := .ext (.ext (.ext .empty twoLayers) U) U

private theorem one_sorted (Γ : Ctx n) : HasType 0 Γ oneLayer piSort := by
  have f : HasType 0 Γ (.lam V productTy) (.pi V piSort) :=
    .lam (.sort trivial) (.sort ⟨trivial,trivial⟩) (product_sorted _)
  exact HasType.app f (.sort trivial)

-- F, x, y are the three context variables. Both Pi layers of F's type
-- require beta. Checking the second argument must first instantiate the first.
theorem second_hidden_layer :
    expose 2 (familyCtx.get 2) [(.var 1 : Tm 3)] = some (oneLayer,1) ∧
    Head.run 1 (oneLayer : Tm 3) [] = some (productTy,0) ∧
    HasType 0 familyCtx (.var 0) U ∧
    HasType 0 familyCtx (.app (.app (.var 2) (.var 1)) (.var 0)) U := by
  have first : Cast 0 familyCtx twoLayers (.pi U oneLayer) :=
    typed_root (.sort trivial) (.pi (.sort trivial) (one_sorted _)) (.sort trivial)
  have second : Cast 0 familyCtx oneLayer productTy :=
    typed_root (.sort trivial) (product_sorted _) (.sort trivial)
  have f : HasType 0 familyCtx (.var 2) twoLayers := .var 2
  have fx : HasType 0 familyCtx (.app (.var 2) (.var 1)) oneLayer :=
    HasType.app (first.apply f) (.var 1)
  have complete : HasType 0 familyCtx (.app (.app (.var 2) (.var 1)) (.var 0)) U :=
    HasType.app (second.apply fx) (.var 0)
  have start : expose 2 (familyCtx.get 2) [(.var 1 : Tm 3)] = some (oneLayer,1) := rfl
  have last : Head.run 1 (oneLayer : Tm 3) [] = some (productTy,0) := rfl
  obtain ⟨prefixLayers⟩ := exposed_prefix _ start
  have recovered := observed_index (params := []) (indices := [.var 1,.var 0]) 2 complete 1
    (by decide) prefixLayers last
  exact ⟨start,last,recovered⟩

end Example

#print axioms typed_root
#print axioms sorted_exposure
#print axioms exposed_prefix
#print axioms checked_layer
#print axioms recover_observed
#print axioms parsed_observed_index
#print axioms observed_index
#print axioms Example.second_hidden_layer
#print axioms Example.sorted_head_without_cast
end Omega.IndexTyping.FamilyExposure
