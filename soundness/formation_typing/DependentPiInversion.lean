import DependentRules

namespace Omega.FormationTyping.DependentPiInversion
open Omega.Dependent Declarative Contextual DependentRules

abbrev HasD (u : Nat) (Γ : Ctx n) (t T : Tm n) := Derivation u Γ (.typing t T)
abbrev EqD (u : Nat) (Γ : Ctx n) (a b T : Tm n) := Derivation u Γ (.conversion a b T)

structure Components (u : Nat) (Γ : Ctx n) (U V A C : Tm n) (B D : Tm (n+1)) : Prop where
  domain : EqD u Γ A C U
  codomain : EqD u (.ext Γ A) B D (wk V)

-- Both conclusions use the left binder. On reversing a comparison, the body
-- derivation moves to the former right binder with all its conversions intact.
theorem Components.reverse (p : Components u Γ (.univ k i) V A C B D) :
    Components u Γ (.univ k i) V C A D B :=
  ⟨.symm p.domain,under_converted_domain (.symm p.domain) (typed_sides p.domain).1 (.symm p.codomain)⟩

theorem Components.append (p : Components u Γ (.univ k i) V A C B D)
    (q : Components u Γ (.univ k i) V C E D F) : Components u Γ (.univ k i) V A E B F :=
  ⟨.trans p.domain q.domain,.trans p.codomain
    (under_converted_domain p.domain (typed_sides p.domain).2 q.codomain)⟩

-- The component sorts are part of the formation evidence, independently of
-- the sort at which an enclosing comparison of the two Pi types was made.
structure PiForm (u : Nat) (Γ : Ctx n) (U V A : Tm n) (B : Tm (n+1)) : Prop where
  domain : HasD u Γ A U
  codomain : HasD u (.ext Γ A) B (wk V)

private theorem singleEnv {Γ : Ctx n} (h : HasD u Γ x P) :
    Environment u (.ext Γ P) Γ (one x) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change HasD u Γ x (plug x (wk P))
    rwa [plug_wk]
  · change HasD u Γ (.var j) (plug x (wk (Γ.get j)))
    rw [plug_wk]
    exact .var j

private theorem lifted {Θ : Ctx m} {Γ : Ctx n} {σ : Sub m n} (h : Environment u Θ Γ σ) (A : Tm m) :
    Environment u (.ext Θ A) (.ext Γ (sub σ A)) (upS σ) := by
  have through (t : Tm m) : sub (upS σ) (wk t) = wk (sub σ t) := by simp only [wk,sub_ren,ren_sub]; rfl
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change HasD u _ (.var 0) (sub (upS σ) (wk A))
    rw [through]; exact .var 0
  · change HasD u _ (wk (σ j)) (sub (upS σ) (wk (Θ.get j)))
    rw [through]; exact weaken (h j) _

-- The index and the type family may themselves require contextual typing.
-- Nothing here assumes that either has a derivation in the base calculus.
theorem index_image (dom : HasD u Γ P (.univ kd i)) (family : HasD u (.ext Γ P) A (.univ k l))
    (valid : l.Scoped u) (eq : EqD u Γ x y P) : EqD u Γ (plug x A) (plug y A) (.univ k l) := by
  obtain ⟨hx,hy⟩ := typed_sides eq
  have fn := Derivation.lam dom (Derivation.sort (k := k) (Γ := .ext Γ P) (l := l) valid) family
  have ax := Derivation.app fn hx
  have ay := Derivation.app fn hy
  have left := substitute family (one x) Γ (singleEnv hx)
  have right := substitute family (one y) Γ (singleEnv hy)
  exact .trans (.symm (.coreEq ax left (.beta .contract)))
    (.trans (.appEq (.coreEq fn fn (.beta .refl)) eq ax ay) (.coreEq ay right (.beta .contract)))

theorem term_image (dom : HasD u Γ P (.univ kd i)) (family : HasD u (.ext Γ P) T (.univ k l))
    (body : HasD u (.ext Γ P) t T) (valid : l.Scoped u) (eq : EqD u Γ x y P) :
    EqD u Γ (plug x t) (plug y t) (plug x T) := by
  obtain ⟨hx,hy⟩ := typed_sides eq
  have fn := Derivation.lam dom family body
  have ax := Derivation.app fn hx
  have ay := Derivation.app fn hy
  have types := index_image dom family valid eq
  have transfer {v} (d : HasD u Γ v (plug y T)) : HasD u Γ v (plug x T) :=
    .convert d (.symm types) (typed_sides types).1
  have left := substitute body (one x) Γ (singleEnv hx)
  have right := substitute body (one y) Γ (singleEnv hy)
  exact .trans (.symm (.coreEq ax left (.beta .contract)))
    (.trans (.appEq (.coreEq fn fn (.beta .refl)) eq ax (transfer ay))
      (.coreEq (transfer ay) (transfer right) (.beta .contract)))

private theorem open_lam {A : Tm m} {B : Tm (m+1)} (σ : Sub m n) :
    Equal (.app (wk (sub σ (.lam A B))) (.var 0)) (sub (upS σ) B) := by
  have beta : Equal (.app (wk (sub σ (.lam A B))) (.var 0))
      (plug (.var 0) (ren (upR Fin.succ) (sub (upS σ) B))) := .beta .contract
  simpa only [FunctionEta.cancel_fresh] using beta

theorem contextual_instance {Γ : Ctx n} {P : Tm n} {A : Tm (n+1)} {B : Tm (n+2)}
    (parameter : HasD u Γ P (.univ kp p)) (domain : HasD u (.ext Γ P) A (.univ kd i))
    (codomain : HasD u (.ext (.ext Γ P) A) B (.univ kc j))
    (si : i.Scoped u) (sj : j.Scoped u) (xy : EqD u Γ x y P) :
    Components u Γ (.univ kd i) (.univ kc j) (plug x A) (plug y A)
      (sub (upS (one x)) B) (sub (upS (one y)) B) ∧
    EqD u Γ (plug x (.pi A B)) (plug y (.pi A B)) (.univ kc (.join i j)) := by
  have domains := index_image parameter domain si xy
  have scope : (Level.join i (.next j)).Scoped u := ⟨si,sj⟩
  have families := term_image parameter (.pi domain (.sort (k := kc) sj))
    (.lam domain (.sort (k := kc) sj) codomain) scope xy
  have both := weaken_conversion families (plug x A)
  have z : HasD u (.ext Γ (plug x A)) (.var 0) (wk (plug x A)) := .var 0
  have lx := Derivation.app (typed_sides both).1 z
  have rx := Derivation.app (typed_sides both).2 z
  have dl := substitute codomain (upS (one x)) _ (lifted (singleEnv (typed_sides xy).1) A)
  have dr := substitute codomain (upS (one y)) _ (lifted (singleEnv (typed_sides xy).2) A)
  have dr' := under_converted_domain domains (typed_sides domains).2 dr
  have c := Derivation.trans (.symm (.coreEq lx dl (open_lam (one x))))
    (.trans (.appEq both (.coreEq z z (.beta .refl)) lx rx) (.coreEq rx dr' (open_lam (one y))))
  exact ⟨⟨domains,c⟩,index_image parameter (.pi domain codomain) ⟨si,sj⟩ xy⟩

theorem core_components (old : PiForm u Γ (.univ k i) V A B)
    (new : PiForm u Γ (.univ k i) V C D) (conv : Equal (.pi A B) (.pi C D)) :
    Components u Γ (.univ k i) V A C B D := by
  obtain ⟨ac,bd⟩ := PiEquality.pi_injective conv
  have dom := Derivation.coreEq old.domain new.domain ac
  exact ⟨dom,.coreEq old.codomain (under_converted_domain dom new.domain new.codomain) bd⟩

-- A path may cross independently instantiated telescopes. Only its edges
-- are classified. Endpoints of a core edge may be arbitrarily beta exposed.
inductive Path (u : Nat) (Γ : Ctx n) (kd : Kind) (i : Level) (kc : Kind) (j : Level) :
    Tm n → Tm (n+1) → Tm n → Tm (n+1) → Prop where
  | core : PiForm u Γ (.univ kd i) (.univ kc j) A B → PiForm u Γ (.univ kd i) (.univ kc j) C D →
      Equal (.pi A B) (.pi C D) → Path u Γ kd i kc j A B C D
  | family {Θ : Ctx m} {σ τ : Sub m n} : Formed u Θ → Coherence.Environment u Θ Γ σ τ →
      Derives u Θ A (.univ kd i) → Derives u (.ext Θ A) B (.univ kc j) →
      Path u Γ kd i kc j (sub σ A) (sub (upS σ) B) (sub τ A) (sub (upS τ) B)
  | contextual {P : Tm n} {A : Tm (n+1)} {B : Tm (n+2)} :
      HasD u Γ P (.univ kp p) → HasD u (.ext Γ P) A (.univ kd i) →
      HasD u (.ext (.ext Γ P) A) B (.univ kc j) → i.Scoped u → j.Scoped u →
      EqD u Γ x y P →
      Path u Γ kd i kc j (plug x A) (sub (upS (one x)) B) (plug y A) (sub (upS (one y)) B)
  | symm : Path u Γ kd i kc j A B C D → Path u Γ kd i kc j C D A B
  | trans : Path u Γ kd i kc j A B C D → Path u Γ kd i kc j C D E F → Path u Γ kd i kc j A B E F

theorem path_invert (h : Path u Γ kd i kc j A B C D) :
    Components u Γ (.univ kd i) (.univ kc j) A C B D ∧
    EqD u Γ (.pi A B) (.pi C D) (.univ kc (.join i j)) := by
  induction h with
  | core a b e => exact ⟨core_components a b e,.coreEq (.pi a.domain a.codomain) (.pi b.domain b.codomain) e⟩
  | family w env dom cod =>
    obtain ⟨d,c,both⟩ := pi_instantiations w env dom cod
    exact ⟨⟨d,c⟩,both⟩
  | contextual p a b i j e => exact contextual_instance p a b i j e
  | symm _ ih => exact ⟨ih.1.reverse,.symm ih.2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.append ih₂.1,.trans ih₁.2 ih₂.2⟩

-- Inverting a path transports an arbitrary complete derivation into the
-- left binder and can also retype its endpoint at the left codomain.
theorem transport_body (h : Path u Γ kd i kc j A B C D) (body : HasD u (.ext Γ C) t D) :
    HasD u (.ext Γ A) t B := by
  have parts := (path_invert h).1
  have moved := under_converted_domain parts.domain (typed_sides parts.domain).2 body
  exact .convert moved (.symm parts.codomain) (typed_sides parts.codomain).1

private abbrev small (k : Kind) : Tm n := .univ k (.lit 0)

-- A family may be indexed by a function and use that index throughout
-- both binders. Its eta expansion supplies the comparison at the index.
theorem eta_indexed_pis {Γ : Ctx n} {X : Tm n} {Y : Tm (n+1)} {A : Tm (n+1)} {B : Tm (n+2)}
    (hx : HasD u Γ X (.univ kx lx)) (hy : HasD u (.ext Γ X) Y (.univ ky ly))
    (hf : HasD u Γ f (.pi X Y))
    (dom : HasD u (.ext Γ (.pi X Y)) A (.univ kd i))
    (cod : HasD u (.ext (.ext Γ (.pi X Y)) A) B (.univ kc j))
    (si : i.Scoped u) (sj : j.Scoped u) :
    let g := Tm.lam X (FunctionEta.freshApp f)
    Components u Γ (.univ kd i) (.univ kc j) (plug f A) (plug g A)
      (sub (upS (one f)) B) (sub (upS (one g)) B) ∧
    EqD u Γ (plug f (.pi A B)) (plug g (.pi A B)) (.univ kc (.join i j)) :=
  contextual_instance (.pi hx hy) dom cod si sj (eta_expansion hf hx hy)

-- Instantiate Z ↦ (x : Z) → Z at the strict-indexed fibers F p and F q.
-- Both components convert contextually. Neither component of the Pi can
-- in general be recovered as ordinary beta/universe equality.
theorem strict_indexed_pis :
    ∃ (Γ : Ctx 4) (L R : Tm 4), Formed 0 Γ ∧
      Components 0 Γ (small .relevant) (small .relevant) L R (wk L) (wk R) ∧
      EqD 0 Γ (.pi L (wk L)) (.pi R (wk R)) (.univ .relevant (.join (.lit 0) (.lit 0))) ∧
      ¬ Equal L R ∧ ¬ Equal (wk L) (wk R) := by
  obtain ⟨Γ,L,R,formed,_,_,fibers,apart⟩ := BinderTransport.distinct_domains
  have e := contextual_instance (Γ := Γ) (P := small .relevant) (A := .var 0) (B := .var 1)
    (.sort trivial) (.var 0) (.var 1) trivial trivial (of_contextual fibers)
  exact ⟨Γ,L,R,formed,e.1,e.2,apart,fun h => apart (BinderTransport.unweaken_equal h)⟩

-- Even the domain-only part of unrestricted inversion, combined with
-- separation of universe kinds, would imply this regularity statement.
-- A hypothetical strict typing of the common universe admits a single
-- proof-irrelevance step between the displayed Pi constructors.
abbrev InvertDomain (u : Nat) (Γ : Ctx n) := ∀ {A C : Tm n} {B D : Tm (n+1)} {k l},
  EqD u Γ (.pi A B) (.pi C D) (.univ k l) →
  ∃ h q, EqD u Γ A C (.univ h q)

theorem strict_sort_obligation {Γ : Ctx n} (invert : InvertDomain u Γ)
    (separate : ∀ {h q}, ¬ EqD u Γ (small .strict) (small .relevant) (.univ h q)) :
    ¬ HasD u Γ (.univ .relevant (.join (.next (.lit 0)) (.next (.lit 0)))) (.univ .strict z) := by
  intro unexpected
  have left : HasD u Γ (.pi (small .strict) (small .relevant))
      (.univ .relevant (.join (.next (.lit 0)) (.next (.lit 0)))) := .pi (.sort trivial) (.sort trivial)
  have right : HasD u Γ (.pi (small .relevant) (small .relevant))
      (.univ .relevant (.join (.next (.lit 0)) (.next (.lit 0)))) := .pi (.sort trivial) (.sort trivial)
  obtain ⟨_,_,absurd⟩ := invert (.strict unexpected left right)
  exact separate absurd

#print axioms core_components
#print axioms index_image
#print axioms term_image
#print axioms contextual_instance
#print axioms path_invert
#print axioms transport_body
#print axioms eta_indexed_pis
#print axioms strict_indexed_pis
#print axioms strict_sort_obligation
end Omega.FormationTyping.DependentPiInversion
