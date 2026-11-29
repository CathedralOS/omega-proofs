import TypedEta
import CertificateKeys

namespace Omega.FormationTyping.EtaShift
open Omega.Dependent Omega.KeyTable CertificateKeys

-- The shift worklist preserves non-variable payloads and child order. Only
-- the second child of Pi and lambda adds a binder to the current cutoff.
inductive Lift : Nat → Tree Payload → Tree Payload → Prop where
  | var : Lift d (.node (1,.index i) []) (.node (1,.index (if i < d then i else i+1)) [])
  | sort : Lift d (.node (2,.universe k l) []) (.node (2,.universe k l) [])
  | pi : Lift d a a' → Lift (d+1) b b' → Lift d (.node (3,.empty) [a,b]) (.node (3,.empty) [a',b'])
  | lam : Lift d a a' → Lift (d+1) b b' → Lift d (.node (4,.empty) [a,b]) (.node (4,.empty) [a',b'])
  | app : Lift d f f' → Lift d x x' → Lift d (.node (5,.empty) [f,x]) (.node (5,.empty) [f',x'])

theorem Lift.unique (a : Lift d t x) (b : Lift d t y) : x = y := by
  induction a generalizing y with
  | var | sort => cases b; rfl
  | pi _ _ l r | lam _ _ l r | app _ _ l r =>
    cases b
    congr 2 <;> solve_by_elim

private def AtCut (d : Nat) (ρ : Ren m n) :=
  ∀ i, (ρ i).val = if i.val < d then i.val else i.val+1

private theorem under (h : AtCut d ρ) : AtCut (d+1) (upR ρ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [upR]
  · change (ρ j).val+1 = if j.val+1 < d+1 then j.val+1 else j.val+1+1
    rw [h j]
    split <;> split <;> omega

private theorem rename_lifts (t : Tm m) (ρ : Ren m n) (h : AtCut d ρ) :
    Lift d (tree t) (tree (ren ρ t)) := by
  induction t generalizing d n with
  | var i =>
    simp only [ren,tree,h i]
    exact .var
  | univ => exact .sort
  | pi _ _ f b => exact .pi (f _ h) (b _ (under h))
  | lam _ _ f b => exact .lam (f _ h) (b _ (under h))
  | app _ _ f a => exact .app (f _ h) (a _ h)

theorem weakening (t : Tm n) : Lift 0 (tree t) (tree (wk t)) :=
  rename_lifts t Fin.succ (by intro i; simp)

-- Interpret the actual shifted handle as a scoped term only after the shift
-- relation is known. This identifies the exact applied function under eta.
theorem applied_handle (h : Lift 0 (tree t) (tree lifted)) :
    Tm.app lifted (.var 0) = FunctionEta.freshApp t := by
  have eq := tree_injective _ _ (h.unique (weakening t))
  rw [eq]
  rfl

#print axioms Lift.unique
#print axioms weakening
#print axioms applied_handle
end Omega.FormationTyping.EtaShift
