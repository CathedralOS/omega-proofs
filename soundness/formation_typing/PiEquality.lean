import Declarative

namespace Omega.FormationTyping.PiEquality
open Omega.Dependent Omega.FormationLevels Omega.IndexTyping
open Omega.FormationTyping.Declarative (Equal)

/-- A parallel step may contract a beta redex and reduce its body and argument
    together. An occurrence of a universe can move to any level with the same
    denotation, at the same relevance. -/
inductive Parallel : {n : Nat} → Tm n → Tm n → Prop where
  | var (i : Fin n) : Parallel (.var i) (.var i)
  | univ : (∀ ρ, denote ρ l = denote ρ l') → Parallel (.univ k l) (.univ k l')
  | pi : Parallel a a' → Parallel b b' → Parallel (.pi a b) (.pi a' b')
  | lam : Parallel a a' → Parallel b b' → Parallel (.lam a b) (.lam a' b')
  | app : Parallel f f' → Parallel a a' → Parallel (.app f a) (.app f' a')
  | contract : Parallel b b' → Parallel a a' → Parallel (.app (.lam A b) a) (plug a' b')

theorem Parallel.refl (t : Tm n) : Parallel t t := by
  induction t with
  | var i => exact .var i
  | univ => exact .univ (fun _ => rfl)
  | pi _ _ a b => exact .pi a b
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b

theorem Parallel.rename {a b : Tm m} (h : Parallel a b) (r : Ren m n) :
    Parallel (ren r a) (ren r b) := by
  induction h generalizing n with
  | var => exact .var _
  | univ h => exact .univ h
  | pi _ _ a b => exact .pi (a _) (b _)
  | lam _ _ a b => exact .lam (a _) (b _)
  | app _ _ a b => exact .app (a _) (b _)
  | contract _ _ b a => rw [ren_plug]; exact .contract (b _) (a _)

private theorem under {s t : Sub m n} (h : ∀ i, Parallel (s i) (t i)) :
    ∀ i, Parallel (upS s i) (upS t i) :=
  Fin.cases (.var 0) (fun j => (h j).rename Fin.succ)

theorem Parallel.substitute {a b : Tm m} (h : Parallel a b) (s t : Sub m n)
    (rel : ∀ i, Parallel (s i) (t i)) : Parallel (sub s a) (sub t b) := by
  induction h generalizing n with
  | var i => exact rel i
  | univ h => exact .univ h
  | pi _ _ a b => exact .pi (a _ _ rel) (b _ _ (under rel))
  | lam _ _ a b => exact .lam (a _ _ rel) (b _ _ (under rel))
  | app _ _ a b => exact .app (a _ _ rel) (b _ _ rel)
  | contract _ _ b a => rw [sub_plug]; exact .contract (b _ _ (under rel)) (a _ _ rel)

theorem Parallel.plug {b b' : Tm (n+1)} {a a' : Tm n} (body : Parallel b b') (arg : Parallel a a') :
    Parallel (Omega.Dependent.plug a b) (Omega.Dependent.plug a' b') :=
  body.substitute (one a) (one a') (Fin.cases arg (fun j => Parallel.var j))

/-- Contract precisely the redexes present in the starting syntax. -/
def develop : {n : Nat} → Tm n → Tm n
  | _, .var i => .var i
  | _, .univ k l => .univ k l
  | _, .pi a b => .pi (develop a) (develop b)
  | _, .lam a b => .lam (develop a) (develop b)
  | _, .app (.lam _ b) a => plug (develop a) (develop b)
  | _, .app f a => .app (develop f) (develop a)

theorem triangle (step : Parallel a b) : Parallel b (develop a) := by
  induction step with
  | var => exact .var _
  | univ h => exact .univ (fun ρ => (h ρ).symm)
  | pi _ _ a b => exact .pi a b
  | lam _ _ a b => exact .lam a b
  | @app n f f' a a' fn arg ifn iarg =>
    cases f with
    | lam A B =>
      cases fn with
      | lam _ _ =>
        cases ifn with
        | lam _ body => exact .contract body iarg
    | var | univ | pi | app => exact .app ifn iarg
  | contract _ _ b a => exact b.plug a

theorem diamond (p : Parallel a b) (q : Parallel a c) :
    ∃ d, Parallel b d ∧ Parallel c d := ⟨develop a,triangle p,triangle q⟩

inductive Steps : Tm n → Tm n → Prop where
  | refl : Steps a a
  | cons : Parallel a b → Steps b c → Steps a c

theorem Steps.trans (p : Steps a b) (q : Steps b c) : Steps a c := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)

private theorem strip (q : Steps a c) : ∀ {b}, Parallel a b → ∃ d, Steps b d ∧ Parallel c d := by
  induction q with
  | refl => intro b p; exact ⟨b,.refl,p⟩
  | cons h _ ih =>
    intro b p
    obtain ⟨w,bw,aw⟩ := diamond p h
    obtain ⟨d,wd,cd⟩ := ih aw
    exact ⟨d,.cons bw wd,cd⟩

theorem confluence (p : Steps a b) (q : Steps a c) : ∃ d, Steps b d ∧ Steps c d := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | cons h _ ih =>
    obtain ⟨w,aw,cw⟩ := strip q h
    obtain ⟨d,bd,wd⟩ := ih aw
    exact ⟨d,bd,.cons cw wd⟩

private def Join (a b : Tm n) := ∃ c, Steps a c ∧ Steps b c

private theorem Join.refl (a : Tm n) : Join a a := ⟨a,.refl,.refl⟩
private theorem Join.step (p : Parallel a b) : Join a b := ⟨_,.cons p .refl,.refl⟩
private theorem Join.symm (p : Join a b) : Join b a := by
  obtain ⟨_,h,j⟩ := p
  exact ⟨_,j,h⟩
private theorem Join.trans (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,ax,bx⟩ := p
  obtain ⟨_,by',cy⟩ := q
  obtain ⟨z,xz,yz⟩ := confluence bx by'
  exact ⟨z,ax.trans xz,cy.trans yz⟩

private theorem Steps.map {f : Tm m → Tm n} (h : ∀ {x y}, Parallel x y → Parallel (f x) (f y))
    (s : Steps a b) : Steps (f a) (f b) := by
  induction s with
  | refl => exact .refl
  | cons p _ ih => exact .cons (h p) ih

private theorem lift₂ {f : Tm m → Tm n → Tm k}
    (h : ∀ {a b c d}, Parallel a b → Parallel c d → Parallel (f a c) (f b d))
    (p : Join a b) (q : Join c d) : Join (f a c) (f b d) := by
  obtain ⟨x,ax,bx⟩ := p
  obtain ⟨y,cy,dy⟩ := q
  exact ⟨f x y,
    (ax.map (f := fun t => f t c) (fun s => h s (.refl c))).trans (cy.map (fun s => h (.refl x) s)),
    (bx.map (f := fun t => f t d) (fun s => h s (.refl d))).trans (dy.map (fun s => h (.refl x) s))⟩

private theorem beta_join (e : ParamAgreement.Beta a b) : Join a b := by
  induction e with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | contract => exact .step (.contract (.refl _) (.refl _))
  | pi _ _ ih jh => exact lift₂ (f := Tm.pi) Parallel.pi ih jh
  | lam _ _ ih jh => exact lift₂ (f := Tm.lam) Parallel.lam ih jh
  | app _ _ ih jh => exact lift₂ (f := Tm.app) Parallel.app ih jh

theorem equal_join (e : Equal a b) : ∃ c, Steps a c ∧ Steps b c := by
  change Join a b
  induction e with
  | beta h => exact beta_join h
  | level h => exact .step (.univ h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | pi _ _ ih jh => exact lift₂ (f := Tm.pi) Parallel.pi ih jh
  | lam _ _ ih jh => exact lift₂ (f := Tm.lam) Parallel.lam ih jh
  | app _ _ ih jh => exact lift₂ (f := Tm.app) Parallel.app ih jh

theorem Parallel.equal (h : Parallel a b) : Equal a b := by
  induction h with
  | var => exact .beta .refl
  | univ h => exact .level h
  | pi _ _ a b => exact .pi a b
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b
  | contract _ _ b a => exact .trans (.app (.lam (.beta .refl) b) a) (.beta .contract)

theorem Steps.equal (h : Steps a b) : Equal a b := by
  induction h with
  | refl => exact .beta .refl
  | cons p _ ih => exact p.equal.trans ih

private theorem pi_descendants {A : Tm n} {B : Tm (n+1)} (s : Steps t u) :
    t = .pi A B → ∃ C D, u = .pi C D ∧ Steps A C ∧ Steps B D := by
  induction s generalizing A B with
  | refl => intro h; exact ⟨_,_,h,.refl,.refl⟩
  | cons p _ ih =>
    intro h
    cases h
    cases p with
    | pi a b =>
      obtain ⟨C,D,eq,ac,bd⟩ := ih rfl
      exact ⟨C,D,eq,.cons a ac,.cons b bd⟩

theorem pi_injective {A C : Tm n} {B D : Tm (n+1)}
    (e : Equal (.pi A B) (.pi C D)) : Equal A C ∧ Equal B D := by
  obtain ⟨u,p,q⟩ := equal_join e
  obtain ⟨_,_,rfl,ax,by'⟩ := pi_descendants p rfl
  obtain ⟨_,_,eq,cx,dy⟩ := pi_descendants q rfl
  cases eq
  exact ⟨ax.equal.trans cx.equal.symm,by'.equal.trans dy.equal.symm⟩

private theorem univ_descendants {t u : Tm n} (steps : Steps t u) :
    t = .univ k l → ∃ l', u = .univ k l' ∧ ∀ ρ, denote ρ l = denote ρ l' := by
  induction steps generalizing k l with
  | refl => intro eq; exact ⟨_,eq,fun _ => rfl⟩
  | cons p _ ih =>
    intro h
    cases h
    cases p with
    | univ levels =>
      obtain ⟨l',eq,tail⟩ := ih rfl
      exact ⟨l',eq,fun ρ => (levels ρ).trans (tail ρ)⟩

theorem lambda_not_product {A R : Tm n} {b S : Tm (n+1)} : ¬ Equal (.lam A b) (.pi R S) := by
  intro e
  obtain ⟨_,l,p⟩ := equal_join e
  have lam {t q : Tm n} (steps : Steps t q) : ∀ X c, t = .lam X c → ∃ Y d, q = .lam Y d := by
    induction steps with
    | refl => exact fun X c h => ⟨X,c,h⟩
    | cons step _ ih => rintro X c rfl; cases step with | lam _ _ => exact ih _ _ rfl
  obtain ⟨_,_,rfl⟩ := lam l _ _ rfl
  obtain ⟨_,_,h,_⟩ := pi_descendants p rfl
  cases h

theorem universe_not_product {A : Tm n} {B : Tm (n+1)} : ¬ Equal (.univ k l) (.pi A B) := by
  intro e
  obtain ⟨_,u,p⟩ := equal_join e
  obtain ⟨_,rfl,_⟩ := univ_descendants u rfl
  obtain ⟨_,_,h,_⟩ := pi_descendants p rfl
  cases h

theorem univ_injective (e : Equal (Tm.univ (n := n) k l) (.univ k' l')) :
    k = k' ∧ ∀ ρ, denote ρ l = denote ρ l' := by
  obtain ⟨u,p,q⟩ := equal_join e
  obtain ⟨_,rfl,exit⟩ := univ_descendants p rfl
  obtain ⟨_,eq,enter⟩ := univ_descendants q rfl
  cases eq
  exact ⟨rfl,fun ρ => (exit ρ).trans (enter ρ).symm⟩

/-- No chain of beta expansions, contractions or universe rewrites can
    convert these two functions by changing relevance inside their domain. -/
theorem different_domain_kinds (B D : Tm (n+1)) (l m : Level) :
    ¬ Equal (.pi (.univ .strict l) B) (.pi (.univ .relevant m) D) := by
  intro e
  exact Kind.noConfusion (univ_injective (pi_injective e).1).1

#print axioms Parallel.substitute
#print axioms diamond
#print axioms confluence
#print axioms equal_join
#print axioms pi_injective
#print axioms univ_injective
#print axioms different_domain_kinds
end Omega.FormationTyping.PiEquality
