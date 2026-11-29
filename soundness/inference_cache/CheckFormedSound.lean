import CheckFormedProtocol
import RuntimePiComparison
import SessionBindings

namespace Omega.Strengthening.Runtime.CheckFormedSound
open ArenaGrants StoredGraph CacheScope.Session
open Omega.DriverFlow.CheckFormed

-- A binder's annotation is read before extending the physical stack.
inductive Bound (read : Reader) : List Key → {n : Nat} → Ctx n → Prop where
  | empty : Bound read [] .empty
  | snoc : Bound read hs Γ → Reads read h (erase A) → Bound read (hs ++ [h]) (.ext Γ A)

variable {read : Reader}

theorem from_graph {v : View ids} (live : reindex read ids = some v)
    {ds : List (DeclRow (Fin ids.length))} (hs : List (Fin ids.length))
    (bound : readBindings (v.graph ds) hs = some ctx) :
    Bound read (hs.map (fun i => ids[i.val])) ctx.ctx := by
  obtain ⟨xs,rfl⟩ : ∃ xs, hs = xs.reverse := ⟨hs.reverse,by simp⟩
  induction xs generalizing ctx with
  | nil => cases bound; exact .empty
  | cons i xs ih =>
    rw [List.reverse_cons,read_bindings_snoc] at bound
    cases prev : readBindings (v.graph ds) xs.reverse with
    | none => simp [prev] at bound
    | some outer =>
      cases input : readTerm (v.graph ds) ids.length outer.depth i with
      | none => simp [prev,input] at bound
      | some A =>
        simp [prev,input] at bound
        subst ctx
        simpa using Bound.snoc (ih prev) ((physical_readback live ds i A).mpr input)

def Checked (read : Reader) (sig : Sig) (Γ : Ctx n) (w goal : Key) :=
  ∃ (t A : Tm n), Reads read w (erase t) ∧ Reads read goal (erase A) ∧ Checks sig Γ t A

-- The operations may update one shared runtime state. Their successful
-- results here describe ordinary rows of the same retained arena and signature.
structure Effects (read : Reader) (sig : Sig) (ops : Ops S Key Nat) : Prop where
  inferred {n} {Γ : Ctx n} {xs h st k later} : Bound read xs Γ → ops.infer st xs h = some (k,later) →
    PhysicalTyping read sig ⟨n,Γ⟩ h k
  sorted {n} {Γ : Ctx n} {X : Tm n} {xs h k st l later} : Bound read xs Γ → ops.sort st xs h k = some (l,later) →
    Reads read k (erase X) → Steps sig X (.univ l)
  inserted {st l k later} : ops.insert st l = some (k,later) → read k = some (.sort l)
  lambda {st h a b} : ops.row st h = some (.lam a b) → read h = some (.lambda a b)
  pi {st h d c} : ops.row st h = some (.pi d c) → read h = some (.pi d c)
  head {n} {Γ : Ctx n} {T : Tm n} {xs st h k later} : Bound read xs Γ → ops.head st xs h = some (k,later) → Reads read h (erase T) →
    ∃ U, Reads read k (erase U) ∧ Steps sig T U
  equalRows {st a d T} : ops.structural st a d = true → Reads read d T → Reads read a T
  compared {n} {Γ : Ctx n} {A D : Tm n} {st xs a d k later l} : Bound read xs Γ → ops.compare st xs a d k = some (true,later) →
    Reads read k (.univ l) → Reads read a (erase A) → Reads read d (erase D) → Conv sig A D

private theorem same {A B : Tm n} (one : Reads read h (erase A)) (two : Reads read h (erase B)) : A = B :=
  Option.some.inj (((scope_exact n _ A).mpr rfl).symm.trans ((scope_exact n _ B).mpr (unique_read one two)))

private theorem join_steps {a b c : Tm n} (x : Steps s a b) (y : Steps s b c) : Steps s a c := by
  induction x with
  | refl => exact y
  | cons h _ ih => exact .cons h (ih y)

private theorem pi_steps {A D : Tm n} {B C : Tm (n+1)} (left : Steps s A D) (right : Steps s B C) :
    Steps s (.pi A B) (.pi D C) := by
  induction left with
  | refl =>
    induction right with
    | refl => exact .refl
    | cons h _ ih => exact .cons (.piR h) ih
  | cons h _ ih => exact .cons (.piL h) ih

private theorem sort_down {T : Tm n} (cv : Conv s T (.univ l)) : Steps s T (.univ l) := by
  obtain ⟨u,left,right⟩ := cv
  cases right with
  | refl => exact left
  | cons st _ => cases st

private theorem formed {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (inferred : ops.infer st xs h = some (k,s₁)) (sorted : ops.sort s₁ xs h k = some (l,s₂)) :
    ∃ (A X : Tm n), Reads read h (erase A) ∧ Synth sig Γ A X ∧ Steps sig X (.univ l) := by
  obtain ⟨A,X,ra,rx,ty⟩ := eff.inferred ctx inferred
  exact ⟨A,X,ra,ty,eff.sorted ctx sorted rx⟩

private theorem fallback {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (expected : Reads read goal (erase (A : Tm n))) (carrier : ops.insert st l = some (k,s₁))
    (inferred : ops.infer s₁ xs w = some (t,s₂)) (compared : ops.compare s₂ xs t goal k = some (true,s₃)) :
    Checked read sig Γ w goal := by
  obtain ⟨e,E,subject,ty,synth⟩ := eff.inferred ctx inferred
  exact ⟨e,A,subject,expected,E,synth,eff.compared ctx compared (.univ (eff.inserted carrier)) ty expected⟩

-- Both domains and both body types reduce to common terms. The body was
-- checked under the lambda's written annotation, so its synthesis uses precisely
-- the context required by the ordinary lambda rule.
private theorem lambda_checked {Γ : Ctx n} {A D : Tm n} {B : Tm (n+1)}
    (witness : read w = some (.lambda a b)) (ra : Reads read a (erase A))
    (expected : Reads read goal (erase T)) (head : Steps sig T (.pi D B))
    (rb : Reads read c (erase B)) (annotation : Synth sig Γ A X) (sort : Steps sig X (.univ l))
    (domains : Conv sig A D) (body : Checked read sig (.ext Γ A) b c) :
    Checked read sig Γ w goal := by
  obtain ⟨t,B',rt,rb',Y,typed,converted⟩ := body
  cases same rb rb'
  obtain ⟨Z,left,right⟩ := domains
  obtain ⟨W,b₁,b₂⟩ := converted
  exact ⟨.lam A t,T,.lam witness ra rt,expected,_,.lam annotation sort typed,
    .pi Z W,pi_steps left b₁,join_steps head (pi_steps right b₂)⟩

private theorem same_annotation {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (expected : Reads read goal (erase (T : Tm n))) (head : ops.head sh xs goal = some (g,s₀))
    (product : ops.row s₀ g = some (.pi d c)) (witness : ops.row sw w = some (.lam a b))
    (inferred : ops.infer s₀ xs d = some (k,s₁)) (sorted : ops.sort s₁ xs d k = some (l,s₂))
    (carrier : ops.insert s₂ l = some (u,s₃)) (structural : ops.structural s₃ a d = true)
    (compared : ops.compare s₃ xs a d u = some (true,s₄))
    (body : ∀ {A : Tm n}, Reads read a (erase A) → Checked read sig (.ext Γ A) b c) :
    Checked read sig Γ w goal := by
  obtain ⟨U,ru,red⟩ := eff.head ctx head expected
  obtain ⟨D,B,rfl,rd,rb⟩ := Root.pi_parts ru (eff.pi product)
  obtain ⟨D',X,rd',ty,down⟩ := formed eff ctx inferred sorted
  cases same rd rd'
  have ra := eff.equalRows structural rd
  exact lambda_checked (eff.lambda witness) ra expected red rb ty down
    (eff.compared ctx compared (.univ (eff.inserted carrier)) ra rd) (body ra)

private theorem converted_annotation {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (expected : Reads read goal (erase (T : Tm n))) (head : ops.head sh xs goal = some (g,s₀))
    (product : ops.row s₀ g = some (.pi d c)) (witness : ops.row sw w = some (.lam a b))
    (carrier : ops.insert s₂ l = some (u,s₃)) (annotation : Checked read sig Γ a u)
    (compared : ops.compare sa xs a d u = some (true,s₄))
    (body : ∀ {A : Tm n}, Reads read a (erase A) → Checked read sig (.ext Γ A) b c) :
    Checked read sig Γ w goal := by
  obtain ⟨U,ru,red⟩ := eff.head ctx head expected
  obtain ⟨D,B,rfl,rd,rb⟩ := Root.pi_parts ru (eff.pi product)
  obtain ⟨A,K,ra,rk,X,ty,cv⟩ := annotation
  have univ : Reads read u (erase (.univ l : Tm n)) := .univ (eff.inserted carrier)
  cases same univ rk
  exact lambda_checked (eff.lambda witness) ra expected red rb ty (sort_down cv)
    (eff.compared ctx compared univ ra rd) (body ra)

private def ordinary (ops : Ops S Key Nat) (xs : List Key) (w goal : Key) (l : Nat) (s : S) :
    Option (Outcome Key × S) := do
  let (u,s₁) ← ops.insert s l
  let (k,s₂) ← ops.infer s₁ xs w
  let (result,s₃) ← ops.compare s₂ xs k goal u
  if result then return (.checked (xs.take xs.length),s₃) else return (.mismatch goal k,s₃)

private theorem ordinary_checked {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (expected : Reads read goal (erase (T : Tm n)))
    (done : ordinary ops xs w goal l s = some (.checked ys,last)) : Checked read sig Γ w goal := by
  obtain ⟨⟨u,s₁⟩,ui,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨k,s₂⟩,inferred,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨answer,s₃⟩,compared,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases answer with
  | false => cases rest
  | true => exact fallback eff ctx expected ui inferred compared

theorem checked {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (done : run ops depth xs w goal s = some (.checked ys,last)) : Checked read sig Γ w goal := by
  induction depth generalizing n xs w goal s ys last with
  | zero => contradiction
  | succ depth ih =>
    obtain ⟨⟨k,s₁⟩,inferred,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨l,s₂⟩,sorted,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨T,_,expected,_,_⟩ := formed eff ctx inferred sorted
    dsimp only at rest
    cases witness : ops.row s₂ w with
    | none => simp [witness] at rest
    | some wr =>
      cases wr with
      | var | const | sort | pi | app =>
        rw [witness] at rest
        exact ordinary_checked eff ctx expected rest
      | lam a b =>
        rw [witness] at rest
        obtain ⟨⟨g,s₃⟩,head,rest⟩ := Option.bind_eq_some_iff.mp rest
        dsimp only at rest
        cases product : ops.row s₃ g with
        | none => simp [product] at rest
        | some gr =>
          cases gr with
          | var | const | sort | lam | app =>
            rw [product] at rest
            exact ordinary_checked eff ctx expected rest
          | pi d c =>
            rw [product] at rest
            obtain ⟨⟨dk,s₄⟩,di,rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨⟨dl,s₅⟩,ds,rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨⟨u,s₆⟩,ins,rest⟩ := Option.bind_eq_some_iff.mp rest
            dsimp only at rest
            cases structural : ops.structural s₆ a d with
            | true =>
              simp only [structural,↓reduceIte] at rest
              obtain ⟨⟨ans,s₇⟩,compared,rest⟩ := Option.bind_eq_some_iff.mp rest
              cases ans with
              | false => cases rest
              | true =>
                obtain ⟨⟨out,s₈⟩,body,rest⟩ := Option.bind_eq_some_iff.mp rest
                cases out with
                | mismatch => cases rest
                | checked zs =>
                  apply same_annotation eff ctx expected head product witness di ds ins structural compared
                  intro A ra
                  exact ih (.snoc ctx ra) body
            | false =>
              simp only [structural, Bool.false_eq_true,↓reduceIte] at rest
              obtain ⟨⟨ann,sa⟩,annRan,rest⟩ := Option.bind_eq_some_iff.mp rest
              cases ann with
              | mismatch => cases rest
              | checked axs =>
                obtain rfl := restores_scope annRan
                obtain ⟨⟨ans,s₇⟩,compared,rest⟩ := Option.bind_eq_some_iff.mp rest
                cases ans with
                | false => cases rest
                | true =>
                  obtain ⟨⟨out,s₈⟩,body,rest⟩ := Option.bind_eq_some_iff.mp rest
                  cases out with
                  | mismatch => cases rest
                  | checked zs =>
                    apply converted_annotation eff ctx expected head product witness ins (ih ctx annRan) compared
                    intro A ra
                    exact ih (.snoc ctx ra) body

-- A signature row already supplies the scoped body and declared type.
-- A specialized check can establish their judgment without allocating
-- another physical handle for the lambda's synthesized Pi type.
theorem checked_terms {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (done : run ops depth xs w goal s = some (.checked ys,last))
    (witness : Reads read w (erase t)) (target : Reads read goal (erase A)) : Checks sig Γ t A := by
  obtain ⟨t',A',rwitness,rtarget,judgment⟩ := checked eff ctx done
  cases same rwitness witness
  cases same rtarget target
  exact judgment

theorem formed_goal {Γ : Ctx n} (eff : Effects read sig ops) (ctx : Bound read xs Γ)
    (done : run ops depth xs w goal s = some (outcome,last)) (target : Reads read goal (erase A)) :
    ∃ l, Checks sig Γ A (.univ l) := by
  obtain ⟨k,s₁,l,s₂,got,sort⟩ := forms_goal done
  obtain ⟨T,X,expected,typing,steps⟩ := formed eff ctx got sort
  cases same expected target
  exact ⟨l,X,typing,.univ l,steps,.refl⟩

#print axioms checked_terms
#print axioms formed_goal
#print axioms checked
#print axioms from_graph
end Omega.Strengthening.Runtime.CheckFormedSound
