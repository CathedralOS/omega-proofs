import SemanticTyping

namespace Omega.Consistency.SemanticTyping
open Omega.Dependent Omega.FormationTyping Omega.IndexTyping Declarative DependentPiInversion Contextual
open RecursiveDecision (UnderBinder)
variable [w : World]

private def Origin (u : Nat) (Γ : Ctx n) (t T : Tm n) : Prop :=
  match t with
  | .var i => Change Γ (Γ.get i) T
  | .lam A t => ∃ C, Typed u (.ext Γ A) t C ∧ Change Γ (.pi A C) T
  | .app f a => ∃ A B, Typed u Γ f (.pi A B) ∧ Typed u Γ a A ∧ Change Γ (plug a B) T
  | _ => True

private theorem generated (p : Typed u Γ t T) : Origin u Γ t T := by
  induction p with
  | var => exact Change.refl
  | sort | pi => trivial
  | lam _ _ b _ _ _ => exact ⟨_,b,.refl⟩
  | app f a _ _ => exact ⟨_,_,f,a,.refl⟩
  | @convert _ _ t _ _ _ path ih =>
    cases t with
    | var => exact Change.trans ih path
    | univ | pi => trivial
    | lam => obtain ⟨C,b,h⟩ := ih; exact ⟨C,b,h.trans path⟩
    | app => obtain ⟨A,B,f,a,h⟩ := ih; exact ⟨A,B,f,a,h.trans path⟩

theorem variable_origin (p : Typed u Γ (.var i) T) : Change Γ (Γ.get i) T := generated p
theorem application_origin (p : Typed u Γ (.app f x) T) :
    ∃ A B, Typed u Γ f (.pi A B) ∧ Typed u Γ x A ∧ Change Γ (plug x B) T := generated p

theorem reduce_step (s : Preservation.WhStep t q) (p : Typed u Γ t T) : Typed u Γ q T := by
  induction s generalizing T with
  | beta =>
    obtain ⟨_,_,fn,arg,target⟩ := application_origin p
    obtain ⟨_,body,pi⟩ := generated fn
    obtain ⟨domains,cods⟩ := pi.products
    have native := Typed.convert arg domains.symm
    exact .convert (.convert (body.substitute (single native)) (cods.reindex (substitution_semantic (single native)))) target
  | function _ ih =>
    obtain ⟨_,_,fn,arg,goal⟩ := application_origin p
    exact .convert (.app (ih fn) arg) goal

private theorem reduce_steps (chain : Head.Reductions count t q) (p : Typed u Γ t T) : Typed u Γ q T := by
  induction chain with
  | done => exact p
  | step one _ ih => exact ih (reduce_step one p)

theorem reduce_head (run : Head.run fuel t [] = some (q,left)) (p : Typed u Γ t T) : Typed u Γ q T :=
  reduce_steps (Head.budget_and_steps _ _ _ run).2 p

-- The syntactic endpoints retain their formation evidence for the next
-- recursive call. The equality itself must hold in every paired assignment.
structure Checked (u : Nat) (Γ : Ctx n) (a b T : Tm n) : Prop where
  left : Typed u Γ a T
  right : Typed u Γ b T
  value : ValueEquality Γ a b T

theorem Checked.coreEq (a : Typed u Γ x T) (b : Typed u Γ y T) (e : Equal x y) : Checked u Γ x y T :=
  ⟨a,b,fun ρ {_ τ} env => (a.interpret ρ env).rewrite (.beta .refl) (e.subst τ)⟩

theorem Checked.symm (h : Checked u Γ x y T) : Checked u Γ y x T :=
  ⟨h.right,h.left,fun ρ {_ _} env => (h.value ρ env.symm).symm⟩

theorem Checked.trans (h : Checked u Γ x y T) (q : Checked u Γ y z T) : Checked u Γ x z T :=
  ⟨h.left,q.right,fun ρ {_ _} e => (h.value ρ e).chain (q.value ρ e.right)⟩

theorem Checked.cast (h : Checked u Γ x y L) (p : Change Γ L R) : Checked u Γ x y R :=
  ⟨.convert h.left p,.convert h.right p,p.equality h.value⟩

theorem Checked.strict (s : Typed u Γ P (.univ .strict l)) (a : Typed u Γ x P) (b : Typed u Γ y P) :
    Checked u Γ x y P :=
  ⟨a,b,fun ρ {_ _} e => strictPair (s.interpret ρ e) (a.interpret ρ e.left) (b.interpret ρ e.right)⟩

theorem Checked.lambda (dom : Typed u Γ A (.univ kd i)) (cod : Typed u (.ext Γ A) B (.univ kc j))
    (v : Checked u (.ext Γ A) x y B) : Checked u Γ (.lam A x) (.lam A y) (.pi A B) :=
  ⟨.lam dom cod v.left,.lam dom cod v.right, fun ρ {_ _} e =>
    lambdaPair (dom.interpret ρ e) (fun xy => cod.interpret ρ (.ext e xy)) (fun xy => v.value ρ (.ext e xy))⟩

theorem Checked.app (functions : Checked u Γ f g (.pi A B)) (args : Checked u Γ x y A)
    (a : Typed u Γ (.app f x) (plug x B)) (b : Typed u Γ (.app g y) (plug x B)) :
    Checked u Γ (.app f x) (.app g y) (plug x B) := by
  refine ⟨a,b,fun ρ {σ τ} e => ?_⟩
  simp only [sub_plug,sub]
  exact (apply_at (functions.value ρ e) (args.value ρ e)).withTypes (by
    simpa only [sub_plug] using a.interpret ρ e)

theorem Checked.index (h : Checked u Γ x y A) (cod : Typed u (.ext Γ A) B (.univ k l)) :
    Change Γ (plug x B) (plug y B) := by
  intro ρ σ τ env

  obtain ⟨r,body⟩ := at_universe.mp (cod.interpret ρ (Envs.ext env.left (h.value ρ env.left)))
  exact .inr ⟨_,_,r,by simpa only [sub_plug,Coherence.instantiate] using body⟩

#print axioms reduce_head
#print axioms Checked.app
#print axioms Checked.index
end Omega.Consistency.SemanticTyping
