import Head

namespace Omega.FormationTyping
open Omega.Dependent Omega.IndexTyping

def Scoped (u : Nat) : Tm n → Prop
  | .var _ => True
  | .univ _ l => l.Scoped u
  | .pi a b | .lam a b | .app a b => Scoped u a ∧ Scoped u b

theorem scoped_ren (t : Tm n) (ρ : Ren n m) (h : Scoped u t) : Scoped u (ren ρ t) := by
  induction t generalizing m with
  | var => trivial
  | univ => exact h
  | pi _ _ ih jk | lam _ _ ih jk => exact ⟨ih _ h.1,jk _ h.2⟩
  | app _ _ ih jk => exact ⟨ih _ h.1,jk _ h.2⟩

theorem scoped_sub (t : Tm n) (σ : Sub n m) (h : Scoped u t) (env : ∀ i, Scoped u (σ i)) :
    Scoped u (sub σ t) := by
  have up {a b} (τ : Sub a b) (ok : ∀ i, Scoped u (τ i)) : ∀ i, Scoped u (upS τ i) :=
    Fin.cases trivial (fun i => scoped_ren _ Fin.succ (ok i))
  induction t generalizing m with
  | var i => exact env i
  | univ => exact h
  | pi _ _ ih jk | lam _ _ ih jk => exact ⟨ih _ h.1 env,jk _ h.2 (up _ env)⟩
  | app _ _ ih jk => exact ⟨ih _ h.1 env,jk _ h.2 env⟩

theorem scoped_step (step : Preservation.WhStep a b) (ok : Scoped u a) : Scoped u b := by
  induction step with
  | beta => exact scoped_sub _ _ ok.1.2 (Fin.cases ok.2 (fun _ => trivial))
  | function _ ih => exact ⟨ih ok.1,ok.2⟩

theorem head_scoped {t v : Tm n} (run : Head.run fuel t [] = some (v,left)) (ok : Scoped u t) : Scoped u v := by
  have keep {a b : Tm n} {k : Nat} (steps : Head.Reductions k a b) : Scoped u a → Scoped u b := by
    induction steps with
    | done => exact id
    | step first _ ih => exact fun h => ih (scoped_step first h)
  exact keep (Head.budget_and_steps _ _ _ run).2 ok

def ContextScoped (u : Nat) (Γ : Ctx n) := ∀ i, Scoped u (Γ.get i)

theorem scoped_ext (h : ContextScoped u Γ) (ok : Scoped u A) : ContextScoped u (.ext Γ A) :=
  Fin.cases (scoped_ren _ Fin.succ ok) (fun i => scoped_ren _ Fin.succ (h i))

private theorem scoped_plug (b : Scoped u B) (x : Scoped u a) : Scoped u (plug a B) :=
  scoped_sub _ _ b (Fin.cases x (fun _ => trivial))

theorem scoped_typing (typed : HasType u Γ t T) (ctx : ContextScoped u Γ) :
    Scoped u t ∧ Scoped u T := by
  induction typed with
  | var i => exact ⟨trivial,ctx i⟩
  | sort h => exact ⟨h,h⟩
  | pi _ _ dom cod =>
    obtain ⟨a,al⟩ := dom ctx
    obtain ⟨b,bl⟩ := cod (scoped_ext ctx a)
    exact ⟨⟨a,b⟩,al,bl⟩
  | lam _ _ _ dom cod val =>
    have a := (dom ctx).1
    have ext := scoped_ext ctx a
    exact ⟨⟨a,(val ext).1⟩,a,(cod ext).1⟩
  | app _ _ fn arg =>
    obtain ⟨f,_,b⟩ := fn ctx
    have a := (arg ctx).1
    exact ⟨⟨f,a⟩,scoped_plug b a⟩
  | convDown _ _ _ _ dom fam arg val =>
    have body := (fam (scoped_ext ctx (dom ctx).1)).1
    exact ⟨(val ctx).1,scoped_plug body (arg ctx).1⟩
  | convUp _ _ _ _ dom fam arg val =>
    have a := (dom ctx).1
    exact ⟨(val ctx).1,⟨a,(fam (scoped_ext ctx a)).1⟩,(arg ctx).1⟩

theorem scope_of_formed_context (formed : WellFormed u Γ) : ContextScoped u Γ := by
  induction formed with
  | empty => exact fun i => Fin.elim0 i
  | ext _ domain ih => exact scoped_ext ih (scoped_typing domain ih).1

#print axioms scoped_typing
#print axioms scope_of_formed_context
#print axioms scoped_sub
#print axioms head_scoped
#print axioms scoped_ext
end Omega.FormationTyping
