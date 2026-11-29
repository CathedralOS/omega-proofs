import Strengthening
import PiEquality

namespace Omega.Strengthening.GlobalTerms
open Omega FormationTyping


abbrev Values (n : Nat) := Nat → Dependent.Tm n
def lower (g : Values m) (v : Fin n → Dependent.Tm m) : Tm n → Dependent.Tm m
  | .var j => v j
  | .const j => g j
  | .univ i => .univ .relevant (.lit i)
  | .app f a => .app (lower g v f) (lower g v a)
  | .pi A B => .pi (lower g v A) (lower (Dependent.wk ∘ g) (Dependent.upS v) B)
  | .lam A b => .lam (lower g v A) (lower (Dependent.wk ∘ g) (Dependent.upS v) b)

abbrev closed (g : Values m) (a : Tm 0) := lower g Fin.elim0 a

private theorem ren_wk (r : Dependent.Ren m p) (t : Dependent.Tm m) :
    Dependent.ren (Dependent.upR r) (Dependent.wk t) = Dependent.wk (Dependent.ren r t) := by simp only [Dependent.wk,Dependent.ren_ren]; rfl
private theorem sub_wk (s : Dependent.Sub m p) (t : Dependent.Tm m) :
    Dependent.sub (Dependent.upS s) (Dependent.wk t) = Dependent.wk (Dependent.sub s t) := by simp only [Dependent.wk,Dependent.sub_ren,Dependent.ren_sub]; rfl

theorem rename_output (t : Tm n) (r : Dependent.Ren m p) (g : Values m) (v : Fin n → Dependent.Tm m) :
    Dependent.ren r (lower g v t) = lower (Dependent.ren r ∘ g) (Dependent.ren r ∘ v) t := by
  induction t generalizing m p with
  | var | const | univ => rfl
  | app _ _ f a => simp only [lower,Dependent.ren,f,a]
  | pi _ _ a b | lam _ _ a b =>
    simp only [lower,Dependent.ren,a,b]
    congr 2
    · funext i; exact ren_wk _ _
    · funext i; exact Fin.cases rfl (fun _ => ren_wk _ _) i

theorem substitute_output (t : Tm n) (s : Dependent.Sub m p) (g : Values m) (v : Fin n → Dependent.Tm m) :
    Dependent.sub s (lower g v t) = lower (Dependent.sub s ∘ g) (Dependent.sub s ∘ v) t := by
  induction t generalizing m p with
  | var | const | univ => rfl
  | app _ _ f a => simp only [lower,Dependent.sub,f,a]
  | pi _ _ a b | lam _ _ a b =>
    simp only [lower,Dependent.sub,a,b]
    congr 2
    · funext i; exact sub_wk _ _
    · funext i; exact Fin.cases rfl (fun _ => sub_wk _ _) i

theorem rename_input (t : Tm n) (r : Ren n p) (g : Values m) (v : Fin p → Dependent.Tm m) :
    lower g v (ren r t) = lower g (v ∘ r) t := by
  induction t generalizing m p with
  | var | const | univ => rfl
  | app _ _ f a => simp only [lower,ren,f,a]
  | pi _ _ a b | lam _ _ a b =>
    simp only [lower,ren,a,b]; congr 2
    funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem substitute_input (t : Tm n) (s : Sub n p) (g : Values m) (v : Fin p → Dependent.Tm m) :
    lower g v (sub s t) = lower g (fun i => lower g v (s i)) t := by
  induction t generalizing m p with
  | var | const | univ => rfl
  | app _ _ f a => simp only [lower,sub,f,a]
  | pi _ _ a b | lam _ _ a b =>
    simp only [lower,sub,a,b]; congr 2
    funext i; refine Fin.cases rfl (fun j => ?_) i
    change lower _ _ (ren Fin.succ (s j)) = Dependent.wk (lower g v (s j))
    rw [rename_input]; exact (rename_output (s j) Fin.succ g v).symm

theorem lower_weaken (t : Tm 0) (g : Values m) (v : Fin n → Dependent.Tm m) :
    lower g v (weaken t) = closed g t := by
  rw [weaken,rename_input]; congr 1; funext i; exact i.elim0

theorem wk_closed (t : Tm 0) (g : Values m) : Dependent.wk (closed g t) = closed (Dependent.wk ∘ g) t := by
  rw [Dependent.wk,closed,rename_output]; congr 1; funext i; exact i.elim0

theorem lower_plug (a : Tm n) (b : Tm (n+1)) (g : Values m) (v : Fin n → Dependent.Tm m) :
    lower g v (plug a b) = Dependent.plug (lower g v a) (lower (Dependent.wk ∘ g) (Dependent.upS v) b) := by
  rw [plug,substitute_input,Dependent.plug,substitute_output]; congr 1
  · funext i; exact (Dependent.plug_wk _ _).symm
  · funext i; exact Fin.cases rfl (fun _ => (Dependent.plug_wk _ _).symm) i

def Unfolds (s : Sig) (g : Values m) :=
  ∀ i d b, s i = some d → d.body = some b → g i = closed g b

theorem Unfolds.wk (h : Unfolds s g) : Unfolds s (Dependent.wk ∘ g) := by
  intro i d b hit body; exact (congrArg Dependent.wk (h i d b hit body)).trans (wk_closed b g)

theorem lower_step {x y : Tm n} (st : Step s x y) (g : Values m) (v : Fin n → Dependent.Tm m)
    (h : Unfolds s g) : PiEquality.Parallel (lower g v x) (lower g v y) := by
  induction st generalizing m with
  | beta => rw [lower_plug]; exact .contract (.refl _) (.refl _)
  | delta hit body => rw [lower,lower_weaken,h _ _ _ hit body]; exact .refl _
  | piL _ ih => exact .pi (ih _ _ h) (.refl _)
  | piR _ ih => exact .pi (.refl _) (ih _ _ h.wk)
  | lamL _ ih => exact .lam (ih _ _ h) (.refl _)
  | lamR _ ih => exact .lam (.refl _) (ih _ _ h.wk)
  | appL _ ih => exact .app (ih _ _ h) (.refl _)
  | appR _ ih => exact .app (.refl _) (ih _ _ h)

theorem lower_steps {x y : Tm n} (st : Steps s x y) (g : Values m) (v : Fin n → Dependent.Tm m)
    (h : Unfolds s g) : PiEquality.Steps (lower g v x) (lower g v y) := by
  induction st with
  | refl => exact .refl
  | cons r _ ih => exact .cons (lower_step r g v h) ih

theorem lower_conv {x y : Tm n} (st : Conv s x y) (g : Values m) (v : Fin n → Dependent.Tm m)
    (h : Unfolds s g) : Declarative.Equal (lower g v x) (lower g v y) := by
  obtain ⟨z,l,r⟩ := st
  exact (lower_steps l g v h).equal.trans (lower_steps r g v h).equal.symm
end Omega.Strengthening.GlobalTerms
