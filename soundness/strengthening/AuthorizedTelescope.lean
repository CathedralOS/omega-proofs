import GlobalTyping

namespace Omega.Strengthening.GlobalTerms
open Omega FormationTyping Declarative

private theorem synth_refs (h : Synth s Γ t T) : ∀ i ∈ refs t, (s i).isSome := by
  induction h with
  | var | sort => simp [refs]
  | const hit => simp [refs,hit]
  | pi _ _ _ _ a b | lam _ _ _ a b | app _ _ _ _ a b =>
    simpa only [refs,List.mem_append,or_imp,forall_and] using And.intro a b

private theorem prefix_refs (h : Checks (before s k) Γ t T) : InSet (· < k) t := by
  obtain ⟨_,ty,_⟩ := h
  intro i hi
  have found := synth_refs ty i hi
  by_cases h : i < k
  · exact h
  · simp [before,h] at found

theorem lower_agree (t : Tm n) (g g' : Values m) (v : Fin n → Dependent.Tm m)
    (same : ∀ i ∈ refs t, g i = g' i) : lower g v t = lower g' v t := by
  induction t generalizing m with
  | var | univ => rfl
  | const i => exact same i (by simp [refs])
  | app A B a b =>
    simp only [lower]; congr 1
    · exact a _ _ _ (fun i hi => same i (List.mem_append_left _ hi))
    · exact b _ _ _ (fun i hi => same i (List.mem_append_right _ hi))
  | pi A B a b | lam A B a b =>
    simp only [lower]; congr 1
    · exact a _ _ _ (fun i hi => same i (List.mem_append_left _ hi))
    · exact b _ _ _ (fun i hi => congrArg Dependent.wk (same i (List.mem_append_right _ hi)))

def assign (g : Values m) (k : Nat) (value : Dependent.Tm m) (i : Nat) :=
  if i = k then value else g i

private theorem stable (h : InSet (· < k) t) (g : Values m) (value : Dependent.Tm m) :
    closed (assign g k value) t = closed g t :=
  lower_agree t _ _ _ (fun i hi => ite_eq_right (Nat.ne_of_lt (h i hi)))

private theorem ty_refs (wf : GoodSig s) (hit : s i = some d) : InSet (· < i) d.ty := by
  obtain ⟨_,check⟩ := (wf _ _ hit).1
  exact prefix_refs check

private theorem body_refs (wf : GoodSig s) (hit : s i = some d) (body : d.body = some b) :
    InSet (· < i) b := prefix_refs ((wf _ _ hit).2 _ body)

private theorem prefix_insert {Δ : Dependent.Ctx m} (wf : GoodSig s) (lookup : s k = some d)
    (old : Realizes u Δ (before s k) g) (x : Dependent.Tm m)
    (xt : Derives u Δ x (closed g d.ty)) (xb : ∀ b, d.body = some b → x = closed g b) :
    Realizes u Δ (before s (k+1)) (assign g k x) := by
  constructor
  · intro i row b hit body
    have hi : i < k+1 := by by_cases hi : i < k+1; exact hi; simp [before,hi] at hit
    have atRow : s i = some row := by simpa [before,hi] using hit
    rw [stable (fun j hj => Nat.lt_of_lt_of_le (body_refs wf atRow body j hj) (Nat.le_of_lt_succ hi))]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · simp only [assign,ite_eq_right (Nat.ne_of_lt lt)]
      exact old.unfolds _ _ _ (by simpa [before,lt] using atRow) body
    · obtain rfl := Option.some.inj (lookup.symm.trans atRow)
      simpa [assign] using xb _ body
  · intro i row hit
    have hi : i < k+1 := by by_cases hi : i < k+1; exact hi; simp [before,hi] at hit
    have atRow : s i = some row := by simpa [before,hi] using hit
    rw [stable (fun j hj => Nat.lt_of_lt_of_le (ty_refs wf atRow j hj) (Nat.le_of_lt_succ hi))]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · simp only [assign,ite_eq_right (Nat.ne_of_lt lt)]
      exact old.typed _ _ (by simpa [before,lt] using atRow)
    · obtain rfl := Option.some.inj (lookup.symm.trans atRow)
      simpa [assign] using xt

-- Each binder in this context names the exact earlier opaque declaration
-- that introduced it. Transparent definitions add only a substitution.
structure Telescope (u : Nat) (s : Sig) (k : Nat) where
  size : Nat
  ctx : Dependent.Ctx size
  values : Values size
  name : Fin size → Nat
  formed : Declarative.Formed u ctx
  realizes : Realizes u ctx (before s k) values
  origin : ∀ j, name j < k ∧ ∃ d, s (name j) = some d ∧ d.body = none ∧ values (name j) = .var j
  hasBinder : ∀ i d, i < k → s i = some d → d.body = none → ∃ j, name j = i

theorem Telescope.distinct (w : Telescope u s k) {i j : Fin w.size} (same : w.name i = w.name j) : i = j := by
  obtain ⟨_,_,_,_,l⟩ := w.origin i
  obtain ⟨_,_,_,_,r⟩ := w.origin j
  rw [same,r] at l
  exact (Dependent.Tm.var.inj l).symm

theorem finite_prefix (wf : GoodSig s) (k u : Nat) : Nonempty (Telescope u s k) := by
  induction k with
  | zero =>
    refine ⟨⟨0,.empty,(fun _ => .univ .relevant (.lit 0)),Fin.elim0,.empty,⟨?_,?_⟩,(fun j => j.elim0),
      fun _ _ lt => by omega⟩⟩
    · intro i d b bad; simp [before] at bad
    · intro i d bad; simp [before] at bad
  | succ k ih =>
    obtain ⟨w⟩ := ih
    cases lookup : s k with
    | none =>
      have eq : before s (k+1) = before s k := by
        funext i
        by_cases hi : i < k
        · simp [before,hi,Nat.lt_succ_of_lt hi]
        · by_cases hj : i < k+1
          · have same : i = k := by omega
            subst i; simp [before,lookup]
          · simp [before,hi,hj]
      refine ⟨{w with
        realizes := eq ▸ w.realizes
        origin := fun j => ⟨Nat.lt_succ_of_lt (w.origin j).1,(w.origin j).2⟩
        hasBinder := ?_}⟩
      intro i row hi hit op
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact w.hasBinder _ _ lt hit op
      · simp [lookup] at hit
    | some d =>
      obtain ⟨⟨l,hT⟩,hb⟩ := wf k d lookup
      have emptyEnv : Locals u w.ctx .empty w.values Fin.elim0 := fun j => j.elim0
      have ty := checks_derives hT w.values Fin.elim0 w.realizes w.formed emptyEnv
        (show Sorted u w.ctx (.univ .relevant (.lit l)) from ⟨_,_,.sort trivial⟩)
      cases body : d.body with
      | none =>
        let A := closed w.values d.ty
        let x : Dependent.Tm (w.size+1) := .var 0
        let newG := assign (Dependent.wk ∘ w.values) k x
        refine ⟨⟨_,.ext w.ctx A,newG,Fin.cases k w.name,.ext w.formed ty,
          prefix_insert wf lookup (w.realizes.wk A) x ?_ (by simp [body]),?_,?_⟩⟩
        · rw [← wk_closed]; exact .var 0
        · intro j; refine Fin.cases ?_ (fun i => ?_) j
          · exact ⟨Nat.lt_succ_self _,d,lookup,body,by simp [newG,assign,x]⟩
          · obtain ⟨lt,r,hit,op,hv⟩ := w.origin i
            exact ⟨Nat.lt_succ_of_lt lt,r,hit,op,by simp [newG,assign,Nat.ne_of_lt lt,hv,Dependent.wk,Dependent.ren]⟩
        · intro i row hi hit op
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
          · obtain ⟨j,named⟩ := w.hasBinder _ _ lt hit op
            exact ⟨j.succ,named⟩
          · exact ⟨0,rfl⟩
      | some b =>
        let x := closed w.values b
        have proved := checks_derives (hb _ body) w.values Fin.elim0 w.realizes w.formed emptyEnv ⟨_,_,ty⟩
        refine ⟨⟨_,w.ctx,assign w.values k x,w.name,w.formed,prefix_insert wf lookup w.realizes x proved ?_,?_,?_⟩⟩
        · intro z hz; obtain rfl := Option.some.inj (body.symm.trans hz); rfl
        · intro i; obtain ⟨lt,r,hit,op,hv⟩ := w.origin i
          exact ⟨Nat.lt_succ_of_lt lt,r,hit,op,by simp [assign,Nat.ne_of_lt lt,hv]⟩
        · intro i row hi hit op
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
          · exact w.hasBinder _ _ lt hit op
          · obtain rfl := Option.some.inj (lookup.symm.trans hit)
            simp [body] at op
end Omega.Strengthening.GlobalTerms
