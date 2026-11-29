import ApplicationAgreement

namespace Omega.FormationTyping.ParallelPreservation
open Omega.Dependent Omega.IndexTyping Omega.FormationLevels Declarative PiEquality

-- Every free level parameter can grow without bound, independently of the
-- others. A successor or maximum cannot erase that dependence.
private def outside (u big i : Nat) := if i < u then 0 else big

private theorem on_scoped (u big : Nat) (l : Level) (sc : l.Scoped u) :
    denote (outside u big) l = denote (fun _ => 0) l := by
  induction l with
  | lit => rfl
  | param => exact ite_eq_left sc
  | next _ ih => exact congrArg Nat.succ (ih sc)
  | join a b ih jh => change max (denote _ a) (denote _ b) = max _ _; rw [ih sc.1,jh sc.2]; rfl

private theorem below_scoped (u big : Nat) (l : Level) (h : denote (outside u big) l < big) :
    l.Scoped u := by
  induction l with
  | lit => trivial
  | param i =>
    change (if i < u then 0 else big) < big at h
    change i < u; split at h <;> omega
  | next a ih =>
    change denote (outside u big) a + 1 < big at h
    exact ih (by omega)
  | join _ _ ih jh =>
    change max _ _ < big at h
    exact ⟨ih ((Nat.max_lt.mp h).1),jh ((Nat.max_lt.mp h).2)⟩

theorem same_scope (e : ∀ ρ, denote ρ l = denote ρ r) (s : l.Scoped u) : r.Scoped u := by
  let big := denote (fun _ => 0) l + 1
  apply below_scoped u big
  rw [← e,on_scoped u big l s]
  exact Nat.lt_succ_self _

private theorem moveBinder (sorted : Derives u Γ A (.univ k l)) (same : Equal A A')
    (typed : Derives u (.ext Γ A) b B) : Derives u (.ext Γ A') b B := by
  have env : ∀ i, Derives u (.ext Γ A') (Tm.var i) (sub Tm.var ((Ctx.ext Γ A).get i)) := by
    intro i
    rw [sub_vars]
    refine Fin.cases ?_ (fun j => Derives.var j.succ) i
    exact .convert (.var 0) (same.rename Fin.succ).symm (rename sorted Fin.succ _ (fun _ => rfl))
  simpa only [sub_vars] using substitute typed Tm.var (.ext Γ A') env

-- A parallel contraction can reduce both a lambda body and its operand.
-- Their application first moves at its original type, then contracts there.
theorem parallel_preserves (formed : Formed u Γ) (typed : Derives u Γ t T) :
    ∀ {q}, Parallel t q → Derives u Γ q T := by
  induction typed with
  | var i => intro q p; cases p; exact .var _
  | @sort _ Γ l k sc =>
    intro q p
    cases p with
    | univ other =>
      exact .convert (.sort (same_scope other sc)) (.level (fun ρ => congrArg Nat.succ (other ρ).symm)) (.sort sc)
  | pi dom cod ih jh =>
    intro q p
    cases p with
    | pi d c => exact .pi (ih formed d) (moveBinder dom d.equal (jh (.ext formed dom) c))
  | lam dom cod body ih jh kh =>
    intro q p
    cases p with
    | lam d b => exact .convert (.lam (ih formed d) (moveBinder dom d.equal cod)
        (moveBinder dom d.equal (kh (.ext formed dom) b))) (.pi d.equal.symm (.beta .refl)) (.pi dom cod)
  | app fn arg ih jh =>
    intro q p
    obtain ⟨_,_,sort⟩ := regularity formed fn
    obtain ⟨_,_,cod⟩ := (pi_parts sort).2
    have result := applied_family cod arg
    cases p with
    | app f a => exact .convert (.app (ih formed f) (jh formed a)) (a.equal.symm.plug_arg _) result
    | contract b a =>
      have fn' := ih formed (.lam (.refl _) b)
      have next := wh_preserves formed (.app fn' (jh formed a)) Preservation.WhStep.beta
      exact .convert next (a.equal.symm.plug_arg _) result
  | convert _ eq sorted ih _ => intro q p; exact .convert (ih formed p) eq sorted

theorem steps_preserve (formed : Formed u Γ) (steps : Steps t q) (typed : Derives u Γ t T) : Derives u Γ q T := by
  induction steps with
  | refl => exact typed
  | cons p _ ih => exact ih (parallel_preserves formed typed p)

-- Type equality joins the two *subjects* of independent typings. Subject
-- reduction and uniqueness at the common reduct then recover their types.
theorem equal_agree (e : Equal a b) : Agree u Γ a b := by
  intro L R formed left right
  obtain ⟨_,p,q⟩ := equal_join e
  exact type_unique (steps_preserve formed p left) (steps_preserve formed q right)

theorem sort_kind (formed : Formed u Γ) (e : Equal A B)
    (left : Derives u Γ A (.univ k l)) (right : Derives u Γ B (.univ j m)) : k = j :=
  (univ_injective (equal_agree e formed left right)).1

#print axioms same_scope
#print axioms parallel_preserves
#print axioms equal_agree
#print axioms sort_kind
end Omega.FormationTyping.ParallelPreservation
