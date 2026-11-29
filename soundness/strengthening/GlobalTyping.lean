import GlobalTerms
import ParallelPreservation

namespace Omega.Strengthening.GlobalTerms
open Omega FormationTyping Declarative

structure Realizes (u : Nat) (Δ : Dependent.Ctx m) (s : Sig) (g : Values m) : Prop where
  unfolds : Unfolds s g
  typed : ∀ i d, s i = some d → Derives u Δ (g i) (closed g d.ty)

abbrev Locals (u : Nat) (Δ : Dependent.Ctx m) (Γ : Ctx n) (g : Values m) (v : Fin n → Dependent.Tm m) :=
  ∀ i, Derives u Δ (v i) (lower g v (Γ.get i))

theorem Realizes.wk {Δ : Dependent.Ctx m} (h : Realizes u Δ s g) (A : Dependent.Tm m) :
    Realizes u (Dependent.Ctx.ext Δ A) s (Dependent.wk ∘ g) := by
  refine ⟨h.unfolds.wk, fun i d hit => ?_⟩
  rw [← wk_closed]; exact Declarative.rename (h.typed i d hit) Fin.succ _ (fun _ => rfl)

theorem lower_wk (a : Tm n) (g : Values m) (v : Fin n → Dependent.Tm m) :
    lower (Dependent.wk ∘ g) (Dependent.upS v) (ren Fin.succ a) = Dependent.wk (lower g v a) := by
  rw [rename_input]; exact (rename_output a Fin.succ g v).symm

theorem localsUnder {Γ : Ctx n} {Δ : Dependent.Ctx m} (env : Locals u Δ Γ g v) (A : Tm n) :
    Locals u (.ext Δ (lower g v A)) (.ext Γ A) (Dependent.wk ∘ g) (Dependent.upS v) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derives _ _ (.var 0) (lower _ _ (ren Fin.succ A))
    rw [lower_wk]; exact .var 0
  · change Derives _ _ (Dependent.wk (v j)) (lower _ _ (ren Fin.succ (Γ.get j)))
    rw [lower_wk]; exact Declarative.rename (env j) Fin.succ _ (fun _ => rfl)

private theorem toSort {Δ : Dependent.Ctx m} {t T : Tm n}
    (typed : Derives u Δ (lower g v t) (lower g v T)) (expose : Steps s T (.univ i))
    (h : Realizes u Δ s g) : Derives u Δ (lower g v t) (.univ .relevant (.lit i)) :=
  .convert typed (lower_steps expose g v h.unfolds).equal (.sort trivial)

theorem synth_derives {Γ : Ctx n} {t T : Tm n} (checked : Synth s Γ t T)
    {Δ : Dependent.Ctx m} (g : Values m) (v : Fin n → Dependent.Tm m)
    (hs : Realizes u Δ s g) (ctx : Declarative.Formed u Δ) (env : Locals u Δ Γ g v) :
    Derives u Δ (lower g v t) (lower g v T) := by
  induction checked generalizing m with
  | var i => exact env i
  | const hit => rw [lower,lower_weaken]; exact hs.typed _ _ hit
  | sort => exact .convert (.sort trivial) (.level (fun _ => rfl)) (.sort trivial)
  | pi _ rx _ ry ia ib =>
    have a := toSort (ia _ _ hs ctx env) rx hs
    have b := toSort (ib _ _ (hs.wk _) (.ext ctx a) (localsUnder env _)) ry (hs.wk _)
    exact .convert (.pi a b) (.level (fun _ => rfl)) (.sort trivial)
  | lam _ rx _ ia it =>
    have a := toSort (ia _ _ hs ctx env) rx hs
    exact lambda_of_inferred ctx a (it _ _ (hs.wk _) (.ext ctx a) (localsUnder env _))
  | app _ rf _ cv ifn ia =>
    have f := ifn _ _ hs ctx env
    have a := ia _ _ hs ctx env
    obtain ⟨_,_,sF⟩ := regularity ctx f
    have exp := lower_steps rf g v hs.unfolds
    have piSorted := ParallelPreservation.steps_preserve ctx exp sF
    obtain ⟨k,l,dom⟩ := (pi_parts piSorted).1
    have fn := Derives.convert f exp.equal piSorted
    have arg := Derives.convert a (lower_conv cv g v hs.unfolds) dom
    rw [lower_plug]; exact .app fn arg

theorem checks_derives {Γ : Ctx n} {t T : Tm n} (checked : Checks s Γ t T)
    {Δ : Dependent.Ctx m} (g : Values m) (v : Fin n → Dependent.Tm m)
    (hs : Realizes u Δ s g) (ctx : Declarative.Formed u Δ) (env : Locals u Δ Γ g v)
    (sorted : Sorted u Δ (lower g v T)) : Derives u Δ (lower g v t) (lower g v T) := by
  obtain ⟨_,inferred,conv⟩ := checked
  obtain ⟨_,_,sorted⟩ := sorted
  exact .convert (synth_derives inferred g v hs ctx env) (lower_conv conv g v hs.unfolds) sorted

end Omega.Strengthening.GlobalTerms
