import ClosureCore

namespace Omega.Strengthening

inductive Tm : Nat → Type where
  | var (i : Fin n) : Tm n
  | const (i : Nat) : Tm n
  | univ (u : Nat) : Tm n
  | pi (A : Tm n) (B : Tm (n+1)) : Tm n
  | lam (A : Tm n) (t : Tm (n+1)) : Tm n
  | app (f a : Tm n) : Tm n

abbrev Ren (m n : Nat) := Fin m → Fin n
abbrev Sub (m n : Nat) := Fin m → Tm n
def upR (r : Ren m n) : Ren (m+1) (n+1) := Fin.cases 0 (fun j => (r j).succ)
def ren (r : Ren m n) : Tm m → Tm n
  | .var i => .var (r i)
  | .const i => .const i
  | .univ u => .univ u
  | .pi A B => .pi (ren r A) (ren (upR r) B)
  | .lam A t => .lam (ren r A) (ren (upR r) t)
  | .app f a => .app (ren r f) (ren r a)
def upS (s : Sub m n) : Sub (m+1) (n+1) := Fin.cases (.var 0) (fun i => ren Fin.succ (s i))
def sub (s : Sub m n) : Tm m → Tm n
  | .var i => s i
  | .const i => .const i
  | .univ u => .univ u
  | .pi A B => .pi (sub s A) (sub (upS s) B)
  | .lam A t => .lam (sub s A) (sub (upS s) t)
  | .app f a => .app (sub s f) (sub s a)
def plug (a : Tm n) : Tm (n+1) → Tm n := sub (Fin.cases a Tm.var)
def weaken (a : Tm 0) : Tm n := ren Fin.elim0 a

def refs : Tm n → List Nat
  | .var _ | .univ _ => []
  | .const i => [i]
  | .app f a => refs f ++ refs a
  | .pi A B | .lam A B => refs A ++ refs B

abbrev InSet (K : Nat → Prop) (t : Tm n) := ∀ i ∈ refs t, K i

private theorem pairRefs {K : Nat → Prop} {a b : List Nat} :
    (∀ i ∈ a ++ b, K i) ↔ (∀ i ∈ a, K i) ∧ (∀ i ∈ b, K i) := by
  simp only [List.mem_append, or_imp, forall_and]

private theorem renSet (r : Ren m n) (t : Tm m) (h : InSet K t) : InSet K (ren r t) := by
  induction t generalizing n with
  | var | const | univ => exact h
  | app _ _ ih jh | pi _ _ ih jh | lam _ _ ih jh =>
    exact pairRefs.mpr ⟨ih _ (pairRefs.mp h).1, jh _ (pairRefs.mp h).2⟩

private theorem subSet (s : Sub m n) (t : Tm m) (h : InSet K t) (hs : ∀ i, InSet K (s i)) :
    InSet K (sub s t) := by
  induction t generalizing n with
  | var => exact hs _
  | const | univ => exact h
  | app _ _ ih jh => exact pairRefs.mpr ⟨ih _ (pairRefs.mp h).1 hs, jh _ (pairRefs.mp h).2 hs⟩
  | pi _ _ ih jh | lam _ _ ih jh =>
    exact pairRefs.mpr ⟨ih _ (pairRefs.mp h).1 hs, jh _ (pairRefs.mp h).2 (Fin.cases (by simp [InSet, upS, refs])
      (fun j => renSet _ _ (hs j)))⟩

private theorem plugSet (ha : InSet K a) (hb : InSet K B) : InSet K (plug a B) :=
  subSet _ _ hb (Fin.cases ha (fun _ => by simp [InSet, refs]))

structure Decl where
  ty : Tm 0
  body : Option (Tm 0)
abbrev Sig := Nat → Option Decl
def deps (s : Sig) (i : Nat) : List Nat :=
  match s i with
  | none => []
  | some D => refs D.ty ++ (D.body.map refs).getD []
def Closed (s : Sig) (K : Nat → Prop) := ∀ i, K i → ∀ j ∈ deps s i, K j
def Agrees (s q : Sig) (K : Nat → Prop) := ∀ i, K i → s i = q i

private theorem declType (h : Closed s K) (hit : s i = some D) (hi : K i) : InSet K D.ty := by
  intro j hj
  exact h i hi j (by simpa [deps, hit] using List.mem_append_left ((D.body.map refs).getD []) hj)

private theorem declBody (h : Closed s K) (hit : s i = some D) (hi : K i)
    (body : D.body = some b) : InSet K b := by
  intro j hj
  exact h i hi j (by simp [deps, hit, body, hj])

inductive Step (s : Sig) : Tm n → Tm n → Prop where
  | beta : Step s (.app (.lam A b) a) (plug a b)
  | delta : s i = some D → D.body = some b → Step s (.const i) (weaken b)
  | piL : Step s A A' → Step s (.pi A B) (.pi A' B)
  | piR : Step s B B' → Step s (.pi A B) (.pi A B')
  | lamL : Step s A A' → Step s (.lam A t) (.lam A' t)
  | lamR : Step s t t' → Step s (.lam A t) (.lam A t')
  | appL : Step s f f' → Step s (.app f a) (.app f' a)
  | appR : Step s a a' → Step s (.app f a) (.app f a')

theorem step_transport (hs : Closed s K) (eq : Agrees s q K) (step : Step s x y)
    (hx : InSet K x) : Step q x y ∧ InSet K y := by
  induction step with
  | beta => exact ⟨.beta, plugSet (pairRefs.mp hx).2 (pairRefs.mp (pairRefs.mp hx).1).2⟩
  | @delta _ i D b hit body =>
    have hi := hx i (by simp [refs])
    exact ⟨.delta ((eq i hi).symm.trans hit) body, renSet _ _ (declBody hs hit hi body)⟩
  | piL _ ih | lamL _ ih | appL _ ih =>
    obtain ⟨r, h⟩ := ih (pairRefs.mp hx).1
    exact ⟨by first | exact .piL r | exact .lamL r | exact .appL r, pairRefs.mpr ⟨h,(pairRefs.mp hx).2⟩⟩
  | piR _ ih | lamR _ ih | appR _ ih =>
    obtain ⟨r, h⟩ := ih (pairRefs.mp hx).2
    exact ⟨by first | exact .piR r | exact .lamR r | exact .appR r, pairRefs.mpr ⟨(pairRefs.mp hx).1,h⟩⟩

inductive Steps (s : Sig) : Tm n → Tm n → Prop where
  | refl : Steps s x x
  | cons : Step s x y → Steps s y z → Steps s x z

theorem steps_transport (hs : Closed s K) (eq : Agrees s q K) (steps : Steps s x y)
    (hx : InSet K x) : Steps q x y ∧ InSet K y := by
  induction steps with
  | refl => exact ⟨.refl,hx⟩
  | cons st _ ih =>
    obtain ⟨r,hy⟩ := step_transport hs eq st hx
    obtain ⟨rs,hz⟩ := ih hy
    exact ⟨.cons r rs,hz⟩

def Conv (s : Sig) (A B : Tm n) := ∃ C, Steps s A C ∧ Steps s B C
theorem conversion_transport (hs : Closed s K) (eq : Agrees s q K) (c : Conv s A B)
    (ha : InSet K A) (hb : InSet K B) : Conv q A B := by
  obtain ⟨C,l,r⟩ := c
  exact ⟨C,(steps_transport hs eq l ha).1,(steps_transport hs eq r hb).1⟩

inductive Ctx : Nat → Type where
  | empty : Ctx 0
  | ext (Γ : Ctx n) (A : Tm n) : Ctx (n+1)
def Ctx.get : {n : Nat} → Ctx n → Fin n → Tm n
  | 0, .empty, i => i.elim0
  | _+1, .ext Γ A, i => Fin.cases (ren Fin.succ A) (fun j => ren Fin.succ (Γ.get j)) i
def ctxRefs : Ctx n → List Nat
  | .empty => []
  | .ext Γ A => ctxRefs Γ ++ refs A
abbrev CtxSet (K : Nat → Prop) (Γ : Ctx n) := ∀ i ∈ ctxRefs Γ, K i
private theorem getSet (Γ : Ctx n) (hg : CtxSet K Γ) (i : Fin n) : InSet K (Γ.get i) := by
  induction Γ with
  | empty => exact i.elim0
  | ext Γ A ih =>
    exact Fin.cases (renSet _ _ (pairRefs.mp hg).2)
      (fun j => renSet _ _ (ih (pairRefs.mp hg).1 j)) i

-- Synthesis retains intermediate types and reductions as explicit premises.
-- Applications expose a Pi by reduction and check the argument by conversion.
inductive Synth (s : Sig) : {n : Nat} → Ctx n → Tm n → Tm n → Prop where
  | var (i) : Synth s Γ (.var i) (Γ.get i)
  | const : s i = some D → Synth s Γ (.const i) (weaken D.ty)
  | sort : Synth s Γ (.univ l) (.univ (l+1))
  | pi : Synth s Γ A X → Steps s X (.univ i) → Synth s (.ext Γ A) B Y → Steps s Y (.univ j)
      → Synth s Γ (.pi A B) (.univ (max i j))
  | lam : Synth s Γ A X → Steps s X (.univ i) → Synth s (.ext Γ A) t B
      → Synth s Γ (.lam A t) (.pi A B)
  | app : Synth s Γ f F → Steps s F (.pi A B) → Synth s Γ a C → Conv s C A
      → Synth s Γ (.app f a) (plug a B)

theorem synth_transport (hs : Closed s K) (eq : Agrees s q K) (typing : Synth s Γ t A)
    (hg : CtxSet K Γ) (ht : InSet K t) : Synth q Γ t A ∧ InSet K A := by
  induction typing with
  | var i => exact ⟨.var i,getSet _ hg i⟩
  | @const i D _ _ hit =>
    have hi := ht i (by simp [refs])
    exact ⟨.const ((eq i hi).symm.trans hit), renSet _ _ (declType hs hit hi)⟩
  | sort => exact ⟨.sort, by simp [InSet, refs]⟩
  | pi _ rx _ ry ia ib =>
    obtain ⟨ta,hx⟩ := ia hg (pairRefs.mp ht).1
    obtain ⟨tb,hy⟩ := ib (pairRefs.mpr ⟨hg,(pairRefs.mp ht).1⟩) (pairRefs.mp ht).2
    exact ⟨.pi ta (steps_transport hs eq rx hx).1 tb (steps_transport hs eq ry hy).1, by simp [InSet, refs]⟩
  | lam _ rx _ ia it =>
    obtain ⟨ta,hx⟩ := ia hg (pairRefs.mp ht).1
    obtain ⟨tt,hb⟩ := it (pairRefs.mpr ⟨hg,(pairRefs.mp ht).1⟩) (pairRefs.mp ht).2
    exact ⟨.lam ta (steps_transport hs eq rx hx).1 tt, pairRefs.mpr ⟨(pairRefs.mp ht).1,hb⟩⟩
  | app _ rf _ c ifn ia =>
    obtain ⟨tf,hF⟩ := ifn hg (pairRefs.mp ht).1
    obtain ⟨ra,hab⟩ := steps_transport hs eq rf hF
    obtain ⟨ta,hC⟩ := ia hg (pairRefs.mp ht).2
    exact ⟨.app tf ra ta (conversion_transport hs eq c hC (pairRefs.mp hab).1),
      plugSet (pairRefs.mp ht).2 (pairRefs.mp hab).2⟩

def Checks (s : Sig) (Γ : Ctx n) (t A : Tm n) := ∃ B, Synth s Γ t B ∧ Conv s B A
theorem checks_transport (hs : Closed s K) (eq : Agrees s q K) (typing : Checks s Γ t A)
    (hg : CtxSet K Γ) (ht : InSet K t) (ha : InSet K A) : Checks q Γ t A := by
  obtain ⟨B,ty,c⟩ := typing
  obtain ⟨ty',hb⟩ := synth_transport hs eq ty hg ht
  exact ⟨B,ty',conversion_transport hs eq c hb ha⟩

inductive GoodCtx (s : Sig) : Ctx n → Prop where
  | empty : GoodCtx s .empty
  | ext : GoodCtx s Γ → Checks s Γ A (.univ i) → GoodCtx s (.ext Γ A)

theorem ctx_transport (hs : Closed s K) (eq : Agrees s q K) (h : GoodCtx s Γ)
    (g : CtxSet K Γ) : GoodCtx q Γ := by
  induction h with
  | empty => exact .empty
  | ext _ ty ih =>
    exact .ext (ih (pairRefs.mp g).1)
      (checks_transport hs eq ty (pairRefs.mp g).1 (pairRefs.mp g).2 (by simp [InSet,refs]))

def before (s : Sig) (k i : Nat) : Option Decl := if i < k then s i else none
def Formed (s : Sig) (d : Decl) :=
  (∃ u, Checks s .empty d.ty (.univ u)) ∧ (∀ b, d.body = some b → Checks s .empty b d.ty)
def GoodSig (s : Sig) := ∀ i d, s i = some d → Formed (before s i) d

private theorem prefixClosed (hs : Closed s K) (k : Nat) : Closed (before s k) K := by
  intro i hi j hj
  by_cases earlier : i < k
  · exact hs i hi j (by simpa [deps,before,earlier] using hj)
  · simp [deps,before,earlier] at hj

private theorem prefixAgrees (eq : Agrees s q K) (k : Nat) : Agrees (before s k) (before q k) K := by
  intro i hi
  simp [before,eq i hi]

noncomputable def restrict (s : Sig) (K : Nat → Prop) (i : Nat) : Option Decl := by
  classical exact if K i then s i else none

theorem restrict_agrees (s : Sig) (K : Nat → Prop) : Agrees s (restrict s K) K := by
  intro i hi
  simp [restrict,hi]

theorem restrict_formed (wf : GoodSig s) (hs : Closed s K) : GoodSig (restrict s K) := by
  intro i d hit
  classical
  by_cases hi : K i
  · have old : s i = some d := by simpa [restrict,hi] using hit
    obtain ⟨⟨u,ty⟩,body⟩ := wf i d old
    have hk := declType hs old hi
    have pr := prefixClosed hs i
    have eq := prefixAgrees (restrict_agrees s K) i
    have empty : CtxSet K .empty := by simp [CtxSet,ctxRefs]
    exact ⟨⟨u,checks_transport pr eq ty empty hk (by simp [InSet,refs])⟩,
      fun b hb => checks_transport pr eq (body b hb) empty (declBody hs old hi hb) hk⟩
  · simp [restrict,hi] at hit

def roots (Γ : Ctx n) (t A : Tm n) := ctxRefs Γ ++ refs t ++ refs A
abbrev Needed (s : Sig) (Γ : Ctx n) (t A : Tm n) := Omega.Closure.Reach (deps s) (roots Γ t A)

private theorem neededClosed (s : Sig) (Γ : Ctx n) (t A : Tm n) : Closed s (Needed s Γ t A) :=
  fun _ h _ e => .step h e

private theorem neededRoots (s : Sig) (Γ : Ctx n) (t A : Tm n) :
    CtxSet (Needed s Γ t A) Γ ∧ InSet (Needed s Γ t A) t ∧ InSet (Needed s Γ t A) A := by
  exact ⟨fun _ h => .root (by simp [roots,h]),fun _ h => .root (by simp [roots,h]),
    fun _ h => .root (by simp [roots,h])⟩

-- The target can change any row outside the closure. Independent formation
-- of newly supplied rows is required when using it as a valid signature.
theorem reinterpret (eq : Agrees s q (Needed s Γ t A)) (ctx : GoodCtx s Γ) (ty : Checks s Γ t A) :
    GoodCtx q Γ ∧ Checks q Γ t A := by
  obtain ⟨g,ht,ha⟩ := neededRoots s Γ t A
  have closed := neededClosed s Γ t A
  exact ⟨ctx_transport closed eq ctx g,checks_transport closed eq ty g ht ha⟩

-- The retained signature contains every checked declaration needed to
-- validate the judgment. Every opaque declaration it retains is authorized.
theorem authorization {allowed : Nat → Prop} (wf : GoodSig s) (ctx : GoodCtx s Γ) (ty : Checks s Γ t A)
    (permit : ∀ i d, Needed s Γ t A i → s i = some d → d.body = none → allowed i) :
    let q := restrict s (Needed s Γ t A)
    GoodSig q ∧ GoodCtx q Γ ∧ Checks q Γ t A ∧ (∀ i d, q i = some d → d.body = none → allowed i) := by
  dsimp only
  obtain ⟨cx,ck⟩ := reinterpret (restrict_agrees s _) ctx ty
  refine ⟨restrict_formed wf (neededClosed s Γ t A),cx,ck,?_⟩
  intro i d hit opaqueBody
  classical
  by_cases hi : Needed s Γ t A i
  · exact permit i d hi (by simpa [restrict,hi] using hit) opaqueBody
  · simp [restrict,hi] at hit

#print axioms conversion_transport
#print axioms synth_transport
#print axioms restrict_formed
#print axioms reinterpret
#print axioms authorization

-- 0 is an opaque type, 1 an opaque inhabitant, 2 a checked type alias,
-- 3 a checked inhabitant declared at that alias, and 4 an unrelated axiom.
private def demo : Sig
  | 0 => some ⟨.univ 0,none⟩
  | 1 => some ⟨.const 0,none⟩
  | 2 => some ⟨.univ 0,some (.const 0)⟩
  | 3 => some ⟨.const 2,some (.const 1)⟩
  | 4 => some ⟨.univ 0,none⟩
  | _ => none

private theorem exactly (ty : Synth s Γ t A) : Checks s Γ t A := ⟨A,ty,A,.refl,.refl⟩
private theorem unfoldAlias {s : Sig} (hit : s 2 = some ⟨.univ 0,some (.const 0)⟩) :
    Steps s (.const 2 : Tm n) (.const 0) :=
  .cons (.delta hit rfl) .refl

theorem demo_formed : GoodSig demo := by
  intro i d hit
  match i with
  | 0 | 4 =>
    simp [demo] at hit
    subst d
    exact ⟨⟨1,exactly .sort⟩,by simp⟩
  | 1 =>
    simp [demo] at hit
    subst d
    exact ⟨⟨0,exactly (.const (i:=0) (D:=⟨.univ 0,none⟩) rfl)⟩,by simp⟩
  | 2 =>
    simp [demo] at hit
    subst d
    refine ⟨⟨1,exactly .sort⟩,?_⟩
    intro b hb
    cases hb
    exact exactly (.const (i:=0) (D:=⟨.univ 0,none⟩) rfl)
  | 3 =>
    simp [demo] at hit
    subst d
    constructor
    · exact ⟨0,exactly (.const (i:=2) (D:=⟨.univ 0,some (.const 0)⟩) rfl)⟩
    · intro b hb
      cases hb
      exact ⟨.const 0,.const (i:=1) (D:=⟨.const 0,none⟩) rfl,.const 0,.refl,unfoldAlias rfl⟩
  | _+5 => simp [demo] at hit

private abbrev demoNeeds := Needed demo .empty (.const 3) (.const 0)
private theorem onlyFirstFour {i} (hi : demoNeeds i) : i < 4 := by
  induction hi with
  | root h => simp [roots,ctxRefs,refs] at h; omega
  | @step u v _ edge ih =>
    have casesU : u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by omega
    rcases casesU with h|h|h|h <;> subst u <;> simp [deps,demo,refs] at edge <;> omega

theorem demo_authorized :
    let q := restrict demo demoNeeds
    GoodSig q ∧ GoodCtx q .empty ∧ Checks q .empty (.const 3) (.const 0) ∧
      (∀ i d, q i = some d → d.body = none → i < 2) := by
  apply authorization demo_formed .empty
  · exact ⟨.const 2,.const (i:=3) (D:=⟨.const 2,some (.const 1)⟩) rfl,
      .const 0,unfoldAlias rfl,.refl⟩
  · intro i d reach hit op
    have h := onlyFirstFour reach
    by_cases low : i < 2
    · exact low
    exfalso
    have casesI : i=2 ∨ i=3 := by omega
    rcases casesI with h|h <;> subst i <;> simp [demo] at hit <;> subst d <;> cases op

theorem demo_dependencies : demoNeeds 2 ∧ demoNeeds 1 ∧ restrict demo demoNeeds 4 = none := by
  have root : demoNeeds 3 := .root (by simp [roots,ctxRefs,refs])
  have h : ¬demoNeeds 4 := fun i => (by have := onlyFirstFour i; omega)
  exact ⟨.step root (by simp [deps,demo,refs]),.step root (by simp [deps,demo,refs]),
    by simp [restrict,h]⟩

#print axioms demo_authorized
#print axioms demo_dependencies

-- A hypothetical conversion rule consults an unmentioned global declaration.
-- Identical endpoints and agreement on their closure cannot justify that rule.
private def GatedConv (s : Sig) (x y : Tm n) := Conv s x y ∨ (s 4).isSome = true
private theorem sort_stays (h : Steps s (.univ u : Tm n) x) : x = .univ u := by
  cases h with
  | refl => rfl
  | cons step _ => cases step

theorem ambient_conversion_breaks_strengthening :
    let x : Tm 0 := .univ 0
    let y : Tm 0 := .univ 1
    let q := restrict demo (Needed demo .empty x y)
    GatedConv demo x y ∧ ¬ GatedConv q x y := by
  dsimp only
  refine ⟨Or.inr rfl,?_⟩
  rintro (⟨z,l,r⟩ | flag)
  · have eq := (sort_stays l).symm.trans (sort_stays r)
    cases eq
  · have empty : ∀ i, ¬Needed demo .empty (.univ 0) (.univ 1) i := by
      intro i h
      induction h with
      | root e => simp [roots,ctxRefs,refs] at e
      | step _ _ ih => exact ih
    simp [restrict,empty 4] at flag

#print axioms ambient_conversion_breaks_strengthening

-- Expand the declaration-only graph into ordinary syntax and signature nodes,
-- as used by a term worklist. A declaration's type and its optional checked
-- body are distinct outgoing edges.
inductive Node where
  | term {n : Nat} (t : Tm n)
  | decl (i : Nat)
def outgoing (s : Sig) : Node → List Node
  | .term (.var _) | .term (.univ _) => []
  | .term (.const i) => [.decl i]
  | .term (.pi A B) | .term (.lam A B) => [.term A,.term B]
  | .term (.app f a) => [.term f,.term a]
  | .decl i => match s i with
    | none => []
    | some d => [.term d.ty] ++ (d.body.map Node.term).toList
def ctxNodes : Ctx n → List Node
  | .empty => []
  | .ext Γ A => ctxNodes Γ ++ [.term A]
abbrev Seen (s : Sig) (rs : List Node) := Omega.Closure.Reach (outgoing s) rs

private theorem termSeen (h : Seen s rs (.term t)) (hi : i ∈ refs t) : Seen s rs (.decl i) := by
  induction t with
  | var | univ => simp [refs] at hi
  | const => simp [refs] at hi; subst_vars; exact .step h (by simp [outgoing])
  | pi _ _ left right | lam _ _ left right | app _ _ left right =>
    rcases List.mem_append.mp hi with hl|hr
    · exact left (.step h (by simp [outgoing])) hl
    · exact right (.step h (by simp [outgoing])) hr

private theorem ctxSeen (g : Ctx n) (h : ∀ v ∈ ctxNodes g, Seen s rs v)
    (hi : i ∈ ctxRefs g) : Seen s rs (.decl i) := by
  induction g with
  | empty => simp [ctxRefs] at hi
  | ext Γ A ih =>
    rcases List.mem_append.mp hi with old|last
    · exact ih (fun v hv => h v (by simp [ctxNodes,hv])) old
    · exact termSeen (h (.term A) (by simp [ctxNodes])) last

theorem needed_seen (h : Needed s Γ t A i) :
    Seen s (ctxNodes Γ ++ [.term t,.term A]) (.decl i) := by
  induction h with
  | root hr =>
    rcases List.mem_append.mp hr with both|ha
    · rcases List.mem_append.mp both with hg|ht
      · exact ctxSeen Γ (fun v hv => .root (List.mem_append_left _ hv)) hg
      · exact termSeen (.root (by simp)) ht
    · exact termSeen (.root (by simp)) ha
  | @step u v _ edge seen =>
    cases hit : s u with
    | none => simp [deps,hit] at edge
    | some d =>
      rcases List.mem_append.mp (by simpa only [deps,hit] using edge) with ht|hb
      · exact termSeen (.step seen (by simp [outgoing,hit])) ht
      · cases body : d.body with
        | none => simp [body] at hb
        | some b =>
          exact termSeen (t:=b) (.step seen (by simp [outgoing,hit,body])) (by simpa [body] using hb)

theorem graph_authorization {n : Nat} {Γ : Ctx n} {t A : Tm n} {allowed : Nat → Prop}
    (wf : GoodSig s) (ctx : GoodCtx s Γ) (ty : Checks s Γ t A)
    (permit : ∀ i d, Seen s (ctxNodes Γ ++ [.term t,.term A]) (.decl i) →
      s i = some d → d.body = none → allowed i) :
    ∃ q, GoodSig q ∧ GoodCtx q Γ ∧ Checks q Γ t A ∧ (∀ i d, q i = some d → d.body = none → allowed i) :=
  ⟨_,authorization wf ctx ty (fun i d h => permit i d (needed_seen h))⟩

#print axioms needed_seen
#print axioms graph_authorization

theorem worklist_authorization {n : Nat} {Γ : Ctx n} {t A : Tm n} {allowed : Nat → Prop}
    (wf : GoodSig s) (ctx : GoodCtx s Γ) (ty : Checks s Γ t A)
    (run : Omega.Closure.Run (outgoing s) [] (ctxNodes Γ ++ [.term t,.term A]) out)
    (permit : ∀ i d, Node.decl i ∈ out → s i = some d → d.body = none → allowed i) :
    ∃ q, GoodSig q ∧ GoodCtx q Γ ∧ Checks q Γ t A ∧ (∀ i d, q i = some d → d.body = none → allowed i) := by
  classical
  exact graph_authorization wf ctx ty (fun i d seen => permit i d ((Omega.Closure.reach_iff_visited run _).mp seen))

#print axioms worklist_authorization
end Omega.Strengthening
