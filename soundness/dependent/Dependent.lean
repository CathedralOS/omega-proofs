import Init

namespace Omega.Dependent

inductive Kind where | relevant | strict
inductive Level where
  | lit (i : Nat) | param (i : Nat) | next (l : Level) | join (l r : Level)

def Level.Scoped (u : Nat) : Level → Prop
  | .lit _ => True
  | .param i => i < u
  | .next l => l.Scoped u
  | .join l r => l.Scoped u ∧ r.Scoped u

inductive Tm : Nat → Type where
  | var (i : Fin n) : Tm n
  | univ (k : Kind) (l : Level) : Tm n
  | pi (A : Tm n) (B : Tm (n+1)) : Tm n
  | lam (A : Tm n) (t : Tm (n+1)) : Tm n
  | app (f a : Tm n) : Tm n

abbrev Ren (m n : Nat) := Fin m → Fin n
abbrev Sub (m n : Nat) := Fin m → Tm n

def upR (r : Ren m n) : Ren (m+1) (n+1) := Fin.cases 0 (fun i => (r i).succ)

def ren (r : Ren m n) : Tm m → Tm n
  | .var i => .var (r i)
  | .univ k l => .univ k l
  | .pi A B => .pi (ren r A) (ren (upR r) B)
  | .lam A t => .lam (ren r A) (ren (upR r) t)
  | .app f a => .app (ren r f) (ren r a)

abbrev wk (t : Tm n) := ren Fin.succ t
def upS (s : Sub m n) : Sub (m+1) (n+1) := Fin.cases (.var 0) (fun i => wk (s i))

def sub (s : Sub m n) : Tm m → Tm n
  | .var i => s i
  | .univ k l => .univ k l
  | .pi A B => .pi (sub s A) (sub (upS s) B)
  | .lam A t => .lam (sub s A) (sub (upS s) t)
  | .app f a => .app (sub s f) (sub s a)

def one (a : Tm n) : Sub (n+1) n := Fin.cases a Tm.var
abbrev plug (a : Tm n) (t : Tm (n+1)) := sub (one a) t

private theorem upR_comp (r : Ren m n) (q : Ren n p) :
    (upR q ∘ upR r) = upR (q ∘ r) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem ren_ren (t : Tm m) (r : Ren m n) (q : Ren n p) :
    ren q (ren r t) = ren (q ∘ r) t := by
  induction t generalizing n p with
  | var | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [ren, ia, ib, upR_comp]

private theorem upS_pre (r : Ren m n) (s : Sub n p) : upS s ∘ upR r = upS (s ∘ r) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem sub_ren (t : Tm m) (r : Ren m n) (s : Sub n p) :
    sub s (ren r t) = sub (s ∘ r) t := by
  induction t generalizing n p with
  | var | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [ren, sub, ia, ib, upS_pre]

private theorem upS_post (s : Sub m n) (r : Ren n p) :
    ren (upR r) ∘ upS s = upS (ren r ∘ s) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change ren (upR r) (wk (s j)) = wk (ren r (s j))
  simp only [wk, ren_ren]
  rfl

theorem ren_sub (t : Tm m) (s : Sub m n) (r : Ren n p) :
    ren r (sub s t) = sub (ren r ∘ s) t := by
  induction t generalizing n p with
  | var | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [ren, sub, ia, ib, upS_post]

private theorem upS_comp (s : Sub m n) (q : Sub n p) :
    sub (upS q) ∘ upS s = upS (sub q ∘ s) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change sub (upS q) (wk (s j)) = wk (sub q (s j))
  simp only [wk, sub_ren, ren_sub]
  rfl

theorem sub_sub (t : Tm m) (s : Sub m n) (q : Sub n p) :
    sub q (sub s t) = sub (sub q ∘ s) t := by
  induction t generalizing n p with
  | var | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [sub, ia, ib, upS_comp]

private theorem upS_vars : upS (@Tm.var n) = @Tm.var (n+1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem sub_vars (t : Tm n) : sub Tm.var t = t := by
  induction t with
  | var | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [sub, upS_vars, ia, ib]

theorem plug_wk (a t : Tm n) : plug a (wk t) = t := by
  change sub (one a) (ren Fin.succ t) = t
  rw [sub_ren]
  exact sub_vars t

theorem ren_plug (t : Tm (m+1)) (a : Tm m) (r : Ren m n) :
    ren r (plug a t) = plug (ren r a) (ren (upR r) t) := by
  simp only [plug, ren_sub, sub_ren]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem sub_plug (t : Tm (m+1)) (a : Tm m) (s : Sub m n) :
    sub s (plug a t) = plug (sub s a) (sub (upS s) t) := by
  simp only [plug, sub_sub]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => (plug_wk (sub s a) (s j)).symm) i

inductive Ctx : Nat → Type where
  | empty : Ctx 0
  | ext (Γ : Ctx n) (A : Tm n) : Ctx (n+1)

def Ctx.get : {n : Nat} → Ctx n → Fin n → Tm n
  | 0, .empty, i => Fin.elim0 i
  | _+1, .ext Γ A, i => Fin.cases (wk A) (fun j => wk (Γ.get j)) i

-- B and t are written under the newest binder. The domain A is outside it.
-- Both directions of conversion below require a well-typed type-level redex.
inductive HasType (u : Nat) : {n : Nat} → Ctx n → Tm n → Tm n → Prop where
  | var (i : Fin n) : HasType u Γ (.var i) (Γ.get i)
  | sort (levelScope : l.Scoped u) : HasType u Γ (.univ k l) (.univ .relevant (.next l))
  | pi (dom : HasType u Γ A (.univ kd i)) (cod : HasType u (.ext Γ A) B (.univ kc j)) :
      HasType u Γ (.pi A B) (.univ kc (.join i j))
  | lam (dom : HasType u Γ A (.univ kd i)) (cod : HasType u (.ext Γ A) B (.univ kc j))
      (body : HasType u (.ext Γ A) t B) : HasType u Γ (.lam A t) (.pi A B)
  | app (fn : HasType u Γ f (.pi A B)) (arg : HasType u Γ a A) :
      HasType u Γ (.app f a) (plug a B)
  | convDown (dom : HasType u Γ A (.univ kd i)) (family : HasType u (.ext Γ A) B (.univ kc j))
      (arg : HasType u Γ a A) (source : HasType u Γ t (.app (.lam A B) a)) :
      HasType u Γ t (plug a B)
  | convUp (dom : HasType u Γ A (.univ kd i)) (family : HasType u (.ext Γ A) B (.univ kc j))
      (arg : HasType u Γ a A) (source : HasType u Γ t (plug a B)) :
      HasType u Γ t (.app (.lam A B) a)

inductive WellFormed (u : Nat) : {n : Nat} → Ctx n → Prop where
  | empty : WellFormed u .empty
  | ext : WellFormed u Γ → HasType u Γ A (.univ k l) → WellFormed u (.ext Γ A)

def TypedRen (Γ : Ctx m) (Δ : Ctx n) (r : Ren m n) : Prop :=
  ∀ i, Δ.get (r i) = ren r (Γ.get i)

private theorem ren_wk (t : Tm m) (r : Ren m n) : ren (upR r) (wk t) = wk (ren r t) := by
  simp only [wk, ren_ren]
  rfl

theorem TypedRen.under {Γ : Ctx m} {Δ : Ctx n} {r : Ren m n} (h : TypedRen Γ Δ r) (A : Tm m) :
    TypedRen (.ext Γ A) (.ext Δ (ren r A)) (upR r) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (ren_wk A r).symm
  · change wk (Δ.get (r j)) = ren (upR r) (wk (Γ.get j))
    rw [h, ren_wk]

theorem rename_typed {Γ : Ctx m} (typing : HasType u Γ t A) (r : Ren m n) (Δ : Ctx n)
    (h : TypedRen Γ Δ r) : HasType u Δ (ren r t) (ren r A) := by
  induction typing generalizing n with
  | var i => rw [← h]; exact .var _
  | sort ok => exact .sort ok
  | pi _ _ ia ib => exact .pi (ia _ _ h) (ib _ _ (h.under _))
  | lam _ _ _ ia ib it => exact .lam (ia _ _ h) (ib _ _ (h.under _)) (it _ _ (h.under _))
  | app _ _ ifn ia => rw [ren_plug]; exact .app (ifn _ _ h) (ia _ _ h)
  | convDown _ _ _ _ idom ib ia it =>
    rw [ren_plug]
    exact .convDown (idom _ _ h) (ib _ _ (h.under _)) (ia _ _ h) (it _ _ h)
  | convUp _ _ _ _ idom ib ia it =>
    apply HasType.convUp (idom _ _ h) (ib _ _ (h.under _)) (ia _ _ h)
    simpa only [ren_plug] using it _ _ h

def TypedSub (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (s : Sub m n) : Prop :=
  ∀ i, HasType u Δ (s i) (sub s (Γ.get i))

private theorem sub_wk (t : Tm m) (s : Sub m n) : sub (upS s) (wk t) = wk (sub s t) := by
  simp only [wk, sub_ren, ren_sub]
  rfl

theorem TypedSub.under {Γ : Ctx m} {Δ : Ctx n} {s : Sub m n} (h : TypedSub u Γ Δ s) (A : Tm m) :
    TypedSub u (.ext Γ A) (.ext Δ (sub s A)) (upS s) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change HasType u _ (.var 0) (sub (upS s) (wk A))
    rw [sub_wk]
    exact .var 0
  · change HasType u _ (wk (s j)) (sub (upS s) (wk (Γ.get j)))
    rw [sub_wk]
    exact rename_typed (h j) Fin.succ _ (fun _ => rfl)

theorem substitution {Γ : Ctx m} (typing : HasType u Γ t A) (s : Sub m n) (Δ : Ctx n)
    (h : TypedSub u Γ Δ s) : HasType u Δ (sub s t) (sub s A) := by
  induction typing generalizing n with
  | var i => exact h i
  | sort ok => exact .sort ok
  | pi _ _ ia ib => exact .pi (ia _ _ h) (ib _ _ (h.under _))
  | lam _ _ _ ia ib it => exact .lam (ia _ _ h) (ib _ _ (h.under _)) (it _ _ (h.under _))
  | app _ _ ifn ia => rw [sub_plug]; exact .app (ifn _ _ h) (ia _ _ h)
  | convDown _ _ _ _ idom ib ia it =>
    rw [sub_plug]
    exact .convDown (idom _ _ h) (ib _ _ (h.under _)) (ia _ _ h) (it _ _ h)
  | convUp _ _ _ _ idom ib ia it =>
    apply HasType.convUp (idom _ _ h) (ib _ _ (h.under _)) (ia _ _ h)
    simpa only [sub_plug] using it _ _ h

private theorem one_typed (h : HasType u Γ a A) : TypedSub u (.ext Γ A) Γ (one a) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change HasType u Γ a (plug a (wk A))
    rwa [plug_wk]
  · change HasType u Γ (.var j) (plug a (wk (Γ.get j)))
    rw [plug_wk]
    exact .var j

theorem beta_preservation (_context : WellFormed u Γ) (dom : HasType u Γ A (.univ kd i))
    (cod : HasType u (.ext Γ A) B (.univ kc j)) (body : HasType u (.ext Γ A) t B)
    (arg : HasType u Γ a A) :
    HasType u Γ (.app (.lam A t) a) (plug a B) ∧ HasType u Γ (plug a t) (plug a B) :=
  ⟨.app (.lam dom cod body) arg, substitution body (one a) Γ (one_typed arg)⟩

private abbrev zero := Level.lit 0
private abbrev U₀ : Tm n := .univ .relevant zero
private abbrev U₁ : Tm n := .univ .relevant (.next zero)
private abbrev types : Ctx 1 := .ext .empty U₁

-- Under X : Type₁ this is (x : X) → X. Inside the codomain, index 1
-- still denotes X and index 0 denotes x.
def identityFamily : Tm 1 := .pi (.var 0) (.var 1)
def identityBody : Tm 1 := .lam (.var 0) (.var 0)

theorem dependent_example :
    HasType 0 .empty (.app (.lam U₁ identityBody) U₀) (.pi U₀ U₀) ∧
    HasType 0 .empty (.lam U₀ (.var 0)) (.pi U₀ U₀) := by
  have x : HasType 0 types (.var 0) U₁ := .var 0
  have xUnder : HasType 0 (.ext types (.var 0)) (.var 1) U₁ := .var 1
  have body : HasType 0 types identityBody identityFamily := .lam x xUnder (.var 0)
  have family : HasType 0 types identityFamily (.univ .relevant (.join (.next zero) (.next zero))) :=
    .pi x xUnder
  exact beta_preservation .empty (.sort (l := .next zero) trivial) family body (.sort (l := zero) trivial)

theorem codomain_depends_on_argument :
    plug (U₀ : Tm 0) identityFamily ≠ plug (.univ .strict zero) identityFamily := by
  intro e
  cases e

#print axioms rename_typed
#print axioms substitution
#print axioms beta_preservation
#print axioms dependent_example
#print axioms codomain_depends_on_argument

end Omega.Dependent
