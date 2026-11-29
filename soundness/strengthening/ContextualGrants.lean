import AuthorizedTelescope
import ArenaGrants
import DependentRules

namespace Omega.Strengthening.GlobalTerms
open Omega FormationTyping Declarative ArenaGrants

-- The target context has one binder per retained opaque row, followed by
-- the caller's original local bindings in their original order.
inductive Extends {m : Nat} (Δ : Dependent.Ctx m) (starts : Values m) :
    {n p : Nat} → Ctx n → Dependent.Ctx p → Values p → (Fin n → Dependent.Tm p) → Prop where
  | empty : Extends Δ starts .empty Δ starts Fin.elim0
  | ext : Extends Δ starts Γ Θ g v →
      Extends Δ starts (.ext Γ A) (.ext Θ (lower g v A)) (Dependent.wk ∘ g) (Dependent.upS v)

private theorem local_context {s : Sig} (h : GoodCtx s Γ) {Δ : Dependent.Ctx m} (g : Values m)
    (sig : Realizes u Δ s g) (ctx : Declarative.Formed u Δ) :
    ∃ (p : Nat) (Θ : Dependent.Ctx p) (g' : Values p) (v : Fin _ → Dependent.Tm p), Extends Δ g Γ Θ g' v ∧
      Declarative.Formed u Θ ∧ Realizes u Θ s g' ∧ Locals u Θ Γ g' v := by
  induction h with
  | empty => exact ⟨_,Δ,g,Fin.elim0,.empty,ctx,sig,fun i => i.elim0⟩
  | ext _ dom ih =>
    obtain ⟨_,Θ,g',v,ex,form,r,l⟩ := ih
    have A := checks_derives dom g' v r form l ⟨_,_,.sort trivial⟩
    exact ⟨_,_,_,_,.ext ex,.ext form A,r.wk _,localsUnder l _⟩

def Bounded (s : Sig) (count : Nat) := ∀ i d, s i = some d → i<count

private theorem whole_prefix (h : Bounded s count) : before s count = s := by
  funext i
  cases hit : s i with
  | none => simp [before,hit]
  | some d => simp [before,h _ _ hit,hit]

def Authorized (u count level : Nat) (s : Sig) (Γ : Ctx n) (t T : Tm n) (grants : List Nat) : Prop :=
    let q := restrict s (Needed s Γ t T)
    ∃ (w : Telescope u q count) (p : Nat) (Θ : Dependent.Ctx p) (g : Values p) (v : Fin n → Dependent.Tm p),
      (∀ j, w.name j ∈ grants) ∧ Extends w.ctx w.values Γ Θ g v ∧ Declarative.Formed u Θ ∧
      Realizes u Θ q g ∧
      Declarative.Derives u Θ (lower g v T) (.univ .relevant (.lit level)) ∧
      DependentRules.Derivation u Θ (.typing (lower g v t) (lower g v T))

-- Both the synthesized and checked judgments use the caller's original
-- witness and goal to choose the declarations they may use.
theorem authorized_context {Γ : Ctx n} {t T : Tm n} {s : Sig} {grants : List Nat}
    (bounded : Bounded s count) (wf : GoodSig s) (ctx : GoodCtx s Γ) (requested : Checks s Γ T (.univ level))
    (permit : ∀ i d, Needed s Γ t T i → s i = some d → d.body = none → i ∈ grants) (u : Nat) :
    let q := restrict s (Needed s Γ t T)
    ∃ (w : Telescope u q count) (p : Nat) (Θ : Dependent.Ctx p) (g : Values p)
      (v : Fin n → Dependent.Tm p), (∀ j, w.name j ∈ grants) ∧ Extends w.ctx w.values Γ Θ g v ∧
      Declarative.Formed u Θ ∧ Realizes u Θ q g ∧ Locals u Θ Γ g v ∧
      Derives u Θ (lower g v T) (.univ .relevant (.lit level)) := by
  let K := Needed s Γ t T
  let q := restrict s K
  have closed := neededClosed s Γ t T
  have finite : Bounded q count := by
    intro i d hit
    classical
    by_cases hi : K i
    · exact bounded _ _ (by simpa [q,restrict,hi] using hit)
    · simp [q,restrict,hi] at hit
  obtain ⟨w⟩ := finite_prefix (restrict_formed wf closed) count u
  have whole : Realizes u w.ctx q w.values := whole_prefix finite ▸ w.realizes
  obtain ⟨cg,_,gt⟩ := neededRoots s Γ t T
  have qctx := ctx_transport closed (restrict_agrees s K) ctx cg
  obtain ⟨p,Θ,g,v,ext,formed,world,locals⟩ := local_context qctx w.values whole w.formed
  have target := checks_transport closed (restrict_agrees s K) requested cg gt (by simp [InSet,refs])
  refine ⟨w,p,Θ,g,v,?_,ext,formed,world,locals,
    checks_derives target g v world formed locals ⟨_,_,.sort trivial⟩⟩
  intro j
  classical
  obtain ⟨_,d,hit,body,_⟩ := w.origin j
  by_cases used : Needed s Γ t T (w.name j)
  · exact permit _ d used (by simpa [restrict,used] using hit) body
  · simp [restrict,used] at hit

-- Formation of the expected type prevents unchecked beta expansions from
-- entering the target through the source's untyped common-reduct comparison.
theorem authorized_judgment {Γ : Ctx n} {t T : Tm n} {s : Sig} {grants : List Nat}
    (bounded : Bounded s count) (wf : GoodSig s) (ctx : GoodCtx s Γ) (checked : Checks s Γ t T)
    (goal : Checks s Γ T (.univ level))
    (permit : ∀ i d, Needed s Γ t T i → s i = some d → d.body = none → i ∈ grants) (u : Nat) :
    Authorized u count level s Γ t T grants := by
  obtain ⟨w,p,Θ,g,v,allowed,ext,formed,world,locals,sorted⟩ := authorized_context bounded wf ctx goal permit u
  obtain ⟨cg,wt,gt⟩ := neededRoots s Γ t T
  have qchecked := checks_transport (neededClosed s Γ t T) (restrict_agrees s _) checked cg wt gt
  exact ⟨w,p,Θ,g,v,allowed,ext,formed,world,sorted,
    DependentRules.of_typing (checks_derives qchecked g v world formed locals ⟨_,_,sorted⟩)⟩

theorem report_authorizes {grants : List Nat} {Γ : Ctx n} {t T : Tm n} {get : H → TermRow H} {rows : Nat → Option (DeclRow H)}
    (agrees : RowsAgree get rows s)
    (bindings : Paired (Represents get) (handles.map Vertex.term) (ctxNodes Γ))
    (witness : Stored get w t) (expected : Stored get e T)
    (report : Report get rows (heapRoots handles w e) found)
    (policy : found.all (fun i => grants.contains i) = true) :
    ∀ i d, Needed s Γ t T i → s i = some d → d.body = none → i ∈ grants := by
  intro i d used hit op
  have seen := (report_exact agrees (same_roots bindings witness expected) report i).mpr
    ⟨needed_seen used,d,hit,op⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp policy i seen)

theorem completed_grants {H : Type} [DecidableEq H] {handles : List H} {w e : H} {out : List (Vertex H)}
    {grants : List Nat} {Γ : Ctx n} {t T : Tm n} {get : H → TermRow H}
    {rows : Nat → Option (DeclRow H)} (bounded : Bounded s count) (wf : GoodSig s) (ctx : GoodCtx s Γ)
    (checked : Checks s Γ t T) (goal : Checks s Γ T (.univ level))
    (agrees : RowsAgree get rows s) (bindings : Paired (Represents get) (handles.map Vertex.term) (ctxNodes Γ))
    (witness : Stored get w t) (expected : Stored get e T)
    (walk : Closure.Run (next get rows) [] (heapRoots handles w e) out)
    (policy : (out.filterMap (onlyOpaque rows)).all grants.contains = true) (u : Nat) :
    Authorized u count level s Γ t T grants :=
  authorized_judgment bounded wf ctx checked goal
    (report_authorizes agrees bindings witness expected (completed_report walk) policy) u

-- A function checked using ordinary declarations admits typed eta at its
-- instantiated product in precisely the same sparse telescope.
theorem authorized_eta {Γ : Ctx n} {t A : Tm n} {B : Tm (n+1)}
    (ok : Authorized u count level s Γ t (.pi A B) grants) :
    let q := restrict s (Needed s Γ t (.pi A B))
    ∃ (w : Telescope u q count) (p : Nat) (Θ : Dependent.Ctx p) (g : Values p) (v : Fin n → Dependent.Tm p),
      (∀ j, w.name j ∈ grants) ∧ Extends w.ctx w.values Γ Θ g v ∧
      DependentRules.Derivation u Θ (.conversion (lower g v t)
        (.lam (lower g v A) (FunctionEta.freshApp (lower g v t))) (lower g v (.pi A B))) := by
  obtain ⟨w,p,Θ,g,v,all,ext,_,_,sorted,typed⟩ := ok
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts sorted
  exact ⟨w,p,Θ,g,v,all,ext,DependentRules.eta_expansion typed (DependentRules.of_typing dom)
    (DependentRules.of_typing cod)⟩

-- A consumer may use every contextual conversion rule, including strict
-- proof irrelevance and typed function eta, with this authorized argument.
theorem use_checked {Γ : Dependent.Ctx n} {t T : Dependent.Tm n} (h : DependentRules.Derivation u Γ (.typing t T))
    (consumer : DependentRules.Derivation u (.ext Γ T) claim) :
    DependentRules.Derivation u Γ (claim.substitute (Dependent.one t)) := by
  apply DependentRules.substitute consumer _ _; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change DependentRules.Derivation _ _ (.typing t (Dependent.plug t (Dependent.wk T)))
    rw [Dependent.plug_wk]; exact h
  · change DependentRules.Derivation _ _ (.typing (.var j) (Dependent.plug t (Dependent.wk (Γ.get j))))
    rw [Dependent.plug_wk]; exact .var j

-- With no caller locals and no opaque grants, the resulting derivation is
-- closed. Checked definitions can still contribute to the witness and type.
theorem no_premises {t T : Tm 0} (ok : Authorized u count level s .empty t T []) :
    ∃ g : Values 0, DependentRules.Derivation u .empty (.typing (closed g t) (closed g T)) := by
  obtain ⟨w,_,_,_,_,allowed,ex,_,_,_,typed⟩ := ok
  cases ex
  rcases w with ⟨n,ctx,g,names,formed,rows,origin,retained⟩
  cases n with
  | zero => cases ctx; exact ⟨_,typed⟩
  | succ i => exact False.elim (List.not_mem_nil (allowed 0))

#print axioms lower_step
#print axioms synth_derives
#print axioms finite_prefix
#print axioms report_authorizes
#print axioms authorized_judgment
#print axioms completed_grants
#print axioms use_checked
#print axioms authorized_eta
#print axioms no_premises
end Omega.Strengthening.GlobalTerms
