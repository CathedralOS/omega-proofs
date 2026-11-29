import Frames
import BinderSemantics

namespace Omega.BinderComposition
open BinderFrames BinderSemantics

variable {F : Nat → Type}

structure Backend (F : Nat → Type) where
  handle : {n : Nat} → Ty F n → Handle
  infer : Scope → Handle → Option Handle
  sort : Scope → Handle → Handle → Option Handle
  leaf : {n : Nat} → Ctx F n → F n → F n → Handle → Nat → Bool

def bindings (b : Backend F) : {n : Nat} → Ctx F n → Scope
  | _, .empty => []
  | _, .extend g a => bindings b g ++ [b.handle a]

abbrev Child := Scope → Query → Option Bool

-- Interpret every successful child reply. A failed child aborts the whole script.
def execute (b : Backend F) (child : Child) : Script → Option (Scope × Bool)
  | .invalid => none
  | .done scope yes => some (scope,yes)
  | .infer scope t next => (b.infer scope t).bind fun v => execute b child (next v)
  | .sort scope t i next => (b.sort scope t i).bind fun v => execute b child (next v)
  | .compare scope q next => (child scope q).bind fun v => execute b child (next v)

-- A typed tree labels the two child calls suspended by the extracted dispatcher.
-- Both callbacks are lazy. A refused domain never runs the codomain computation.
def evaluateBinder (b : Backend F) (scope : Scope) (l r : Binder) (policy : Nat)
    (domains codomains : Handle → Option Bool) : Option Bool :=
  let child : Child := fun g q =>
    if g = scope ∧ q.terms.left = l.domain ∧ q.terms.right = r.domain ∧ q.retained = policy then domains q.shared
    else if g = scope ++ [l.domain] ∧ q.terms.left = l.codomain ∧ q.terms.right = r.codomain ∧ q.retained = policy then codomains q.shared
    else none
  (execute b child (shipped scope l r policy)).bind fun (finished, yes) =>
    if finished = scope then some yes else none

theorem accepted_children (b : Backend F) (g : Scope) (l r : Binder) (policy : Nat)
    (dom cod : Handle → Option Bool) (success : evaluateBinder b g l r policy dom cod = some true)
    (same : l.kind = r.kind) :
    ∃ u v, dom u = some true ∧ cod v = some true := by
  have longer : g ++ [l.domain] ≠ g := by
    intro h
    have := congrArg List.length h
    simp at this
  simp only [evaluateBinder, continuation_exact g l r policy same, rule, execute] at success
  cases hd : b.infer g l.domain <;> simp [hd] at success
  rename_i i
  cases hs : b.sort g l.domain i <;> simp [hs] at success
  rename_i u
  cases hd' : dom u with
  | none => simp [hd'] at success
  | some d =>
    cases d with
    | false => simp [hd', execute] at success
    | true =>
      simp [hd', execute, longer] at success
      cases hi : b.infer (g ++ [l.domain]) l.codomain <;> simp [hi] at success
      rename_i j
      cases hj : b.sort (g ++ [l.domain]) l.codomain j <;> simp [hj] at success
      rename_i v
      cases hc : cod v with
      | none => simp [hc] at success
      | some c =>
        cases c with
        | false => simp [hc] at success
        | true => exact ⟨u, v, hd', hc⟩

def compareTree (b : Backend F) (policy : Nat) (shared : Handle) {n : Nat} (Γ : Ctx F n)
    (left right : Ty F n) : Option Bool :=
  match left, right with
  | .leaf l, .leaf r => some (b.leaf Γ l r shared policy)
  | .pi a c, .pi d e =>
      evaluateBinder b (bindings b Γ) ⟨.pi,b.handle a,b.handle c⟩ ⟨.pi,b.handle d,b.handle e⟩ policy
        (fun s => compareTree b policy s Γ a d) (fun s => compareTree b policy s (.extend Γ a) c e)
  | .sigma a c, .sigma d e =>
      evaluateBinder b (bindings b Γ) ⟨.sigma,b.handle a,b.handle c⟩ ⟨.sigma,b.handle d,b.handle e⟩ policy
        (fun s => compareTree b policy s Γ a d) (fun s => compareTree b policy s (.extend Γ a) c e)
  | _, _ => some false

def leafAccepts (b : Backend F) (p : Nat) : Rel F := fun Γ a c => ∃ s, b.leaf Γ a c s p = true

theorem formed_result {b : Backend F} {g : Scope} {l r : Binder} {policy i u j v : Nat}
    (dom cod : Handle → Option Bool) (same : l.kind = r.kind)
    (hi : b.infer g l.domain = some i) (hu : b.sort g l.domain i = some u)
    (hj : b.infer (g ++ [l.domain]) l.codomain = some j)
    (hv : b.sort (g ++ [l.domain]) l.codomain j = some v) :
    evaluateBinder b g l r policy dom cod =
      (dom u).bind (fun equal => if equal then cod v else some false) := by
  have longer : g ++ [l.domain] ≠ g := by
    intro h
    have := congrArg List.length h
    simp at this
  rw [evaluateBinder, continuation_exact g l r policy same]
  simp only [rule,execute]
  cases hd : dom u with
  | none => simp [hi,hu,hd]
  | some d =>
    cases d with
    | false => simp [hi,hu,hd,execute]
    | true =>
      cases hc : cod v with
      | none => simp [hi,hu,hj,hv,hd,hc,longer,execute]
      | some c => simp [hi,hu,hj,hv,hd,hc,longer,execute]

-- When all sort queries succeed and leaf conversion is independent of the
-- chosen sort handle, the extracted recursive computation decides the same
-- relation as the independent reference comparison, for true and false alike.
theorem total_agreement {b : Backend F} (p s : Nat) (lc : LeafCheck F)
    (total : ∀ g t, ∃ i u, b.infer g t = some i ∧ b.sort g t i = some u)
    (leaf : ∀ {n} (Γ : Ctx F n) a c u, b.leaf Γ a c u p = lc Γ a c)
    {Γ : Ctx F n} (l r : Ty F n) :
    compareTree b p s Γ l r = some (check lc Γ l r) := by
  induction l generalizing s with
  | leaf a => cases r <;> simp [compareTree,check,leaf]
  | pi a c ihA ihC =>
    cases r <;> simp only [compareTree,check] <;> try rfl
    rename_i d e
    obtain ⟨_,_,hi,hu⟩ := total (bindings b Γ) (b.handle a)
    obtain ⟨_,_,hj,hv⟩ := total (bindings b Γ ++ [b.handle a]) (b.handle c)
    rw [formed_result (l := ⟨.pi,b.handle a,b.handle c⟩) (r := ⟨.pi,b.handle d,b.handle e⟩) _ _ rfl hi hu hj hv]
    cases h : check lc Γ a d <;> simp [ihA,ihC,h]
  | sigma a c ihA ihC =>
    cases r <;> simp only [compareTree,check] <;> try rfl
    rename_i d e
    obtain ⟨_,_,hi,hu⟩ := total (bindings b Γ) (b.handle a)
    obtain ⟨_,_,hj,hv⟩ := total (bindings b Γ ++ [b.handle a]) (b.handle c)
    rw [formed_result (l := ⟨.sigma,b.handle a,b.handle c⟩) (r := ⟨.sigma,b.handle d,b.handle e⟩) _ _ rfl hi hu hj hv]
    cases h : check lc Γ a d <;> simp [ihA,ihC,h]

theorem run_derives {b : Backend F} {Γ : Ctx F n} {left right : Ty F n} {p s : Nat}
    (ok : compareTree b p s Γ left right = some true) :
    Converts (leafAccepts b p) Γ left right := by
  induction left generalizing s with
  | leaf a =>
    cases right <;> simp [compareTree] at ok
    exact .leaf ⟨s,ok⟩
  | pi a c ihd ihc =>
    cases right <;> simp only [compareTree] at ok <;> try contradiction
    obtain ⟨_,_,hd,hc⟩ := accepted_children _ _ _ _ _ _ _ ok rfl
    exact .pi (ihd hd) (ihc hc)
  | sigma a c ihd ihc =>
    cases right <;> simp only [compareTree] at ok <;> try contradiction
    obtain ⟨_,_,hd,hc⟩ := accepted_children _ _ _ _ _ _ _ ok rfl
    exact .sigma (ihd hd) (ihc hc)

theorem run_sound {V : Type u} {b : Backend F} {m : Model V} {d : Prim F V}
    {Γ : Ctx F n} {left right : Ty F n} {p s : Nat} (leaves : LeafSound (leafAccepts b p) m d)
    (ok : compareTree b p s Γ left right = some true) : SemEq m d Γ left right :=
  nested_sound leaves (run_derives ok)

#print axioms accepted_children
#print axioms formed_result
#print axioms total_agreement
#print axioms run_derives
#print axioms run_sound
end Omega.BinderComposition
