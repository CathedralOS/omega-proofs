import RecursiveDecision
import ParallelPreservation

namespace Omega.FormationTyping.NeutralOrigin
open Omega.Dependent Omega.IndexTyping Declarative RecursiveDecision

inductive Neutral : Tm n → Prop where
  | var (i : Fin n) : Neutral (.var i)
  | app : Neutral f → Neutral (.app f x)

def origin : Tm n → Option (Fin n × Nat)
  | .var i => some (i,0)
  | .app f _ => (origin f).map fun (i,k) => (i,k+1)
  | _ => none

private theorem focused {t : Tm n} (h : Neutral t) (xs : List (Tm n)) :
    ∃ i, (Head.focus t xs).1 = .var i := by
  induction h generalizing xs with
  | var i => exact ⟨i,rfl⟩
  | app _ ih => exact ih (_ :: xs)

theorem neutral_stable (h : Neutral t) (fuel : Nat) : Head.run fuel t [] = some (t,fuel) := by
  obtain ⟨i,focus⟩ := focused h []
  have eq := Head.focus_term t []
  cases fuel <;> unfold Head.run <;> simp [focus,Head.contract] at * <;> exact eq

-- The function child is the only one that can change the head variable.
-- Each argument gets its own unrestricted conversion trace.
def stopsStrict : Trace u Γ a b T → Bool
  | .strict _ => true
  | .heads _ _ next => stopsStrict next
  | .application _ _ _ fns => stopsStrict fns
  | _ => false

inductive Route (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Tm n → Bool → Prop where
  | shared : a = b → Route u Γ a b T false
  | strict : Derives u Γ T (.univ .strict l) → Route u Γ a b T true
  | app : Derives u Γ f F → Head.run fuel F [] = some (.pi A B,left) →
      Trace u Γ x y A → Route u Γ f g F stop → Route u Γ (.app f x) (.app g y) T stop

theorem neutral_route (t : Trace u Γ a b T) (na : Neutral a) (nb : Neutral b) :
    Route u Γ a b T (stopsStrict t) := by
  induction t with
  | strict s => exact .strict s
  | identical eq => exact .shared eq
  | «variable» eq => exact .shared (congrArg Tm.var eq)
  | heads lh rh next ih =>
    have hl := (neutral_stable na _).symm.trans lh
    have hr := (neutral_stable nb _).symm.trans rh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ih na nb
  | application fn expose args fns _ ih =>
    cases na with | app l =>
      cases nb with | app r => exact .app fn expose args (ih l r)
  | bothLambda | etaLeft => cases na
  | etaRight => cases nb

theorem Route.common_origin (route : Route u Γ a b T false) : origin a = origin b := by
  generalize eq : false = stop at route
  induction route with
  | shared e => rw [e]
  | strict => contradiction
  | app _ _ _ _ ih => simp only [origin,ih eq]

theorem Route.strict_result (route : Route u Γ a b T true)
    (formed : Formed u Γ) (typed : Derives u Γ a T) : ∃ l, Derives u Γ T (.univ .strict l) := by
  generalize eq : true = stop at route
  induction route with
  | shared => contradiction
  | strict s => exact ⟨_,s⟩
  | app fn expose _ _ ih =>
    obtain ⟨_,strict⟩ := ih fn eq
    have sortedPi := head_preserves formed strict expose
    obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts sortedPi
    have kind := (PiEquality.univ_injective (type_unique (.pi dom cod) sortedPi)).1
    obtain ⟨x,fiber⟩ := application_parts formed typed (at_exposed_type formed fn expose)
    obtain ⟨_,_,goal⟩ := regularity formed typed
    rw [← ParallelPreservation.sort_kind formed fiber (applied_family cod x) goal,kind] at goal
    exact ⟨_,goal⟩

-- On a real completed run strictness cannot stop at a proper function
-- prefix. It would make the entire left result strict, and the public
-- dispatcher would already have returned before looking at either term.
theorem run_neutral_route (formed : Formed u Γ) (typed : Derives u Γ a T)
    (na : Neutral a) (nb : Neutral b)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) :
    (run_trace formed ok).immediateStrict = true ∨ Route u Γ a b T false := by
  have path := neutral_route (run_trace formed ok) na nb
  cases e : stopsStrict (run_trace formed ok) with
  | false => rw [e] at path; exact .inr path
  | true =>
    rw [e] at path
    obtain ⟨_,s⟩ := path.strict_result formed typed
    exact .inl (run_strict_immediate formed s ok)

theorem run_function_path (formed : Formed u Γ) (typed : Derives u Γ a T)
    (na : Neutral a) (nb : Neutral b)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) :
    stopsStrict (run_trace formed ok) = (run_trace formed ok).immediateStrict := by
  let t := run_trace formed ok
  have path := neutral_route t na nb
  cases branch : stopsStrict t with
  | true =>
    rw [branch] at path
    obtain ⟨_,s⟩ := path.strict_result formed typed
    exact (run_strict_immediate formed s ok).symm
  | false =>
    change false = t.immediateStrict
    have result (d : Trace u Γ a b T) (h : stopsStrict d = false) : false = d.immediateStrict := by
      cases d <;> first | rfl | contradiction
    exact result t branch

inductive Argument (u : Nat) (Γ : Ctx n) (x y A : Tm n) : Prop where
  | identical : x = y → Argument u Γ x y A
  | recorded : Trace u Γ x y A → Argument u Γ x y A

-- The root type is the actual declaration. Each next type is the previous
-- Pi's codomain instantiated at that side's own argument.
inductive NativeSpine (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Tm n → Tm n → Prop where
  | declaration (i : Fin n) : NativeSpine u Γ (.var i) (.var i) (Γ.get i) (Γ.get i)
  | app : NativeSpine u Γ f g L R →
      Equal L (.pi A B) → Equal R (.pi C D) →
      Derives u Γ f (.pi A B) → Derives u Γ g (.pi C D) →
      Derives u Γ x A → Derives u Γ y C → Argument u Γ x y A →
      NativeSpine u Γ (.app f x) (.app g y) (plug x B) (plug y D)

private def ApplicationAt (u : Nat) (Γ : Ctx n) (t T : Tm n) : Prop :=
  match t with
  | .app f x => ∃ A B, Derives u Γ f (.pi A B) ∧ Derives u Γ x A ∧ Equal (plug x B) T
  | _ => True

private theorem application_at (h : Derives u Γ t T) : ApplicationAt u Γ t T := by
  induction h with
  | app f a _ _ => exact ⟨_,_,f,a,.beta .refl⟩
  | @convert _ _ t _ _ _ _ _ equal _ ih _ =>
    cases t with
    | app =>
      obtain ⟨_,_,f,x,result⟩ := ih
      exact ⟨_,_,f,x,result.trans equal⟩
    | _ => trivial
  | _ => trivial

theorem application_inputs (h : Derives u Γ (.app f x) T) :
    ∃ A B, Derives u Γ f (.pi A B) ∧ Derives u Γ x A ∧ Equal (plug x B) T := application_at h

private theorem shared_typings (n : Neutral a) (typed : Derives u Γ a T) :
    ∃ L, NativeSpine u Γ a a L L ∧ Equal L T := by
  induction n generalizing T with
  | var i => exact ⟨_,.declaration i,type_unique (.var i) typed⟩
  | app _ ih =>
    obtain ⟨A,B,fn,x,result⟩ := application_at typed
    obtain ⟨L,rest,pi⟩ := ih fn
    exact ⟨_,.app rest pi pi fn fn x x (.identical rfl),result⟩

theorem Route.native (path : Route u Γ a b T false) (na : Neutral a)
    (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b U) :
    ∃ L R, NativeSpine u Γ a b L R ∧ Equal L T ∧ Equal R U := by
  generalize eq : false = stop at path
  induction path generalizing U with
  | shared e =>
    cases e
    obtain ⟨L,spine,same⟩ := shared_typings na ta
    exact ⟨L,L,spine,same,same.trans (type_unique ta tb)⟩
  | strict => contradiction
  | app fn expose _ _ ih =>
    cases na with | app nf =>
      have leftPi := at_exposed_type formed fn expose
      obtain ⟨x,leftResult⟩ := application_parts formed ta leftPi
      obtain ⟨_,_,g,y,rightResult⟩ := application_at tb
      obtain ⟨L,R,route,l,r⟩ := ih nf fn g eq
      exact ⟨_,_,.app route (l.trans (type_unique fn leftPi)) r leftPi g x y (.recorded ‹Trace ..›),
        leftResult,rightResult⟩

theorem run_native_spine (formed : Formed u Γ) (na : Neutral a) (nb : Neutral b)
    (ta : Derives u Γ a T) (tb : Derives u Γ b U)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) :
    (run_trace formed ok).immediateStrict = true ∨
      ∃ L R, NativeSpine u Γ a b L R ∧ Equal L T ∧ Equal R U :=
  (run_neutral_route formed ta na nb ok).imp_right fun route => route.native na formed ta tb

private def notApp : Tm n → Prop
  | .app .. => False
  | _ => True

private theorem focus_head (t : Tm n) (xs : List (Tm n)) : notApp (Head.focus t xs).1 := by
  induction t with
  | app _ _ ih _ => exact ih (_::xs)
  | _ => trivial

private theorem stopped {t q : Tm n} (ok : Head.run fuel t xs = some (q,left)) :
    ∃ h args, q = args.foldl Tm.app h ∧ notApp h ∧ Head.contract h args = none := by
  induction fuel generalizing t xs with
  | zero =>
    unfold Head.run at ok
    split at ok
    next hc => exact ⟨_,_,(Prod.mk.inj (Option.some.inj ok)).1.symm,focus_head _ _,hc⟩
    next => contradiction
  | succ f ih =>
    unfold Head.run at ok
    split at ok
    next hc => exact ⟨_,_,(Prod.mk.inj (Option.some.inj ok)).1.symm,focus_head _ _,hc⟩
    next => exact ih ok

private def isPi : Tm n → Bool
  | .pi .. => true
  | _ => false

private theorem fixedPi (path : PiEquality.Steps a b) (h : isPi a = true) : isPi b = true := by
  induction path with
  | refl => exact h
  | cons step _ ih =>
    apply ih
    cases step <;> first | rfl | contradiction

private def isUniv : Tm n → Bool
  | .univ .. => true
  | _ => false

private theorem fixedUniv (path : PiEquality.Steps a b) (h : isUniv a = true) : isUniv b = true := by
  induction path with
  | refl => exact h
  | cons step _ ih =>
    apply ih
    cases step <;> first | rfl | contradiction

private theorem different_heads {A : Tm n} {B : Tm (n+1)} : ¬ Equal (.univ k l) (.pi A B) := by
  intro eq
  obtain ⟨q,s,p⟩ := PiEquality.equal_join eq
  have hu := fixedUniv s rfl
  have hp := fixedPi p rfl
  cases q <;> contradiction

theorem typable_prefix (xs : List (Tm n)) (t : Tm n)
    (ok : Typable u Γ (xs.foldl Tm.app t)) : Typable u Γ t := by
  induction xs generalizing t with
  | nil => exact ok
  | cons a xs ih =>
    obtain ⟨_,p⟩ := ih (.app t a) ok
    exact app_function_typable p

private theorem neutral_fold (xs : List (Tm n)) (h : Neutral t) : Neutral (xs.foldl Tm.app t) := by
  induction xs generalizing t with
  | nil => exact h
  | cons _ _ ih => exact ih (.app h)

-- An exposed well-typed application must be variable-headed in this calculus.
-- A lambda with a pending operand would reduce. Universes and Pi types cannot
-- have a function type. The fragment has no constant constructors.
theorem normalized_application (formed : Formed u Γ) (typed : Derives u Γ t T)
    (ok : Head.run fuel t [] = some (.app f x,left)) : Neutral (.app f x) := by
  obtain ⟨h,args,result,simple,idle⟩ := stopped ok
  have typing := head_preserves formed typed ok
  cases args with
  | nil => simp only [List.foldl_nil] at result; subst h; contradiction
  | cons first rest =>
    have full : Typable u Γ (rest.foldl Tm.app (.app h first)) := ⟨_,result ▸ typing⟩
    obtain ⟨_,headApp⟩ := typable_prefix rest _ full
    obtain ⟨A,B,fn,_,_⟩ := application_at headApp
    cases h with
    | var i => rw [result]; exact neutral_fold _ (.var i)
    | app => contradiction
    | lam => contradiction
    | univ => exact False.elim (different_heads (type_unique (.sort (fn.scope formed.scope).1) fn))
    | pi =>
      obtain ⟨⟨_,_,d⟩,⟨_,_,c⟩⟩ := pi_parts fn
      exact False.elim (different_heads (type_unique (.pi d c) fn))

-- A stopped raw application has no lambda at its head. This syntactic
-- fact also applies to a right operand typed by contextual transport.
inductive Inert : Tm n → Prop where
  | var (i : Fin n) : Inert (.var i)
  | univ : Inert (.univ k l)
  | pi : Inert (.pi A B)
  | app : Inert f → Inert (.app f x)

private theorem inert_fold (xs : List (Tm n)) (h : Inert t) : Inert (xs.foldl Tm.app t) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (.app h)

theorem normalized_inert (h : Head.run fuel t [] = some (.app f x,left)) : Inert (.app f x) := by
  obtain ⟨q,args,out,simple,idle⟩ := stopped h
  cases args with
  | nil => simp only [List.foldl_nil] at out; subst q; contradiction
  | cons z zs =>
    rw [out]
    cases q with
    | var i => exact inert_fold _ (.var i)
    | univ => exact inert_fold _ .univ
    | pi => exact inert_fold _ .pi
    | lam | app => contradiction

private theorem inert_focus {t : Tm n} (h : Inert t) (xs : List (Tm n)) :
    Head.contract (Head.focus t xs).1 (Head.focus t xs).2 = none := by
  induction h generalizing xs with
  | app _ ih => exact ih (_ :: xs)
  | var | univ | pi => rfl

theorem Inert.stable (h : Inert t) (fuel : Nat) : Head.run fuel t [] = some (t,fuel) := by
  cases fuel <;> unfold Head.run <;> simp only [inert_focus h,Head.focus_term,List.foldl_nil]

theorem Inert.at_pi (h : Inert f) (ctx : Formed u Γ) (fPi : Derives u Γ f (.pi A B)) : Neutral f := by
  cases h with
  | var i => exact .var i
  | app fn => exact normalized_application ctx fPi ((Inert.app fn).stable 0)
  | univ => exact False.elim (different_heads (type_unique (.sort (fPi.scope ctx.scope).1) fPi))
  | pi =>
    obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩ := pi_parts fPi
    exact False.elim (different_heads (type_unique (.pi a b) fPi))

theorem route_with_inert_right (tr : Trace u Γ a b T) (na : Neutral a) (ib : Inert b) :
    Route u Γ a b T (stopsStrict tr) := by
  induction tr with
  | strict h => exact .strict h
  | identical h => exact .shared h
  | «variable» h => exact .shared (congrArg Tm.var h)
  | heads l r child ih =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((neutral_stable na _).symm.trans l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((ib.stable _).symm.trans r))
    exact ih na ib
  | application fn e args fns _ ih =>
    cases na with | app n =>
     cases ib with | app j => exact .app fn e args (ih n j)
  | bothLambda | etaLeft => cases na
  | etaRight => cases ib

theorem Route.right_neutral (route : Route u Γ a b T false) (na : Neutral a) : Neutral b := by
  generalize stop : false = k at route
  induction route with
  | shared e => exact e ▸ na
  | strict => contradiction
  | app _ _ _ _ ih => cases na with | app n => exact .app (ih n stop)

theorem run_exposed_spine (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b U)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (lh : Head.run f₀ a [] = some (.app f x,mid)) (rh : Head.run mid b [] = some (.app g y,last))
    (child : Trace u Γ (.app f x) (.app g y) T) (chosen : run_trace formed ok = .heads lh rh child) :
    Route u Γ (.app f x) (.app g y) T false ∧
      ∃ L R, NativeSpine u Γ (.app f x) (.app g y) L R ∧ Equal L T ∧ Equal R U := by
  have na := normalized_application formed ta lh
  have nb := normalized_application formed tb rh
  have path := neutral_route child na nb
  have leftHead := head_preserves formed ta lh
  cases branch : stopsStrict child with
  | false =>
    rw [branch] at path
    exact ⟨path,path.native na formed leftHead (head_preserves formed tb rh)⟩
  | true =>
    rw [branch] at path
    obtain ⟨_,s⟩ := path.strict_result formed leftHead
    have early := run_strict_immediate formed s ok
    rw [chosen] at early
    contradiction

namespace Examples

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev endo : Tm n := .pi U U
private abbrev proofContext (k : Kind) : Ctx 5 :=
  .ext (.ext (.ext (.ext (.ext .empty (.univ k (.lit 0))) (.var 0)) (.var 1))
    (.pi (.var 2) endo)) U
private abbrev functionContext : Ctx 4 :=
  .ext (.ext (.ext (.ext .empty endo) endo) (.pi endo endo)) U

private theorem proofsFormed (k : Kind) : Formed 0 (proofContext k) :=
  .ext (.ext (.ext (.ext (.ext .empty (.sort trivial)) (.var 0)) (.var 1))
    (.pi (.var 2) (.pi (.sort trivial) (.sort trivial)))) (.sort trivial)
private theorem endoSort {Γ : Ctx n} : Derives 0 Γ (endo : Tm n) (.univ .relevant (.join (.next (.lit 0)) (.next (.lit 0)))) :=
  .pi (.sort trivial) (.sort trivial)
private theorem functionsFormed : Formed 0 functionContext :=
  .ext (.ext (.ext (.ext .empty endoSort) endoSort) (.pi endoSort endoSort)) (.sort trivial)

private abbrev two (x : Tm (n+2)) : Tm (n+2) := .app (.app (.var 1) x) (.var 0)
private abbrev eta (i : Fin 4) : Tm 4 := .lam U (FunctionEta.freshApp (.var i))

private inductive Rule where
  | strict | etaLeft | etaRight | other
  deriving DecidableEq

private def rule : Trace u Γ a b T → Rule
  | .heads _ _ c => rule c
  | .strict _ => .strict
  | .etaLeft .. => .etaLeft
  | .etaRight .. => .etaRight
  | _ => .other

private def domainRule : Trace u Γ a b T → Rule
  | .heads _ _ c => domainRule c
  | .application _ _ x _ => rule x
  | _ => .other

private def inner : Trace u Γ a b T → Rule
  | .heads _ _ c => inner c
  | .application _ _ _ fn => domainRule fn
  | _ => .other

private def observed {Γ : Ctx n} (formed : Formed 0 Γ) (a b : Tm n) : Option (Nat × Rule) := do
  let (left,t) ← acceptedTrace formed 16 16 8 a b U 8
  return (left,inner t)

-- In (h p) z and (h q) z, the function prefixes have the same neutral
-- declaration h but their argument comparison really uses irrelevance.
theorem actual_strict_argument :
    Derives 0 (proofContext .strict) (two (.var 3)) U ∧
    Derives 0 (proofContext .strict) (two (.var 2)) U ∧
    observed (proofsFormed .strict) (two (.var 3)) (two (.var 2)) = some (8,.strict) ∧
    run 0 16 16 8 (proofContext .relevant) (two (.var 3)) (two (.var 2)) U 8 = some (false,8) := by
  exact ⟨.app (A := U) (B := U) (.app (B := endo) (.var 1) (.var 3)) (.var 0),
    .app (A := U) (B := U) (.app (B := endo) (.var 1) (.var 2)) (.var 0),by decide,by decide⟩

-- Replacing p and q by a function and its expansion makes the same inner
-- argument use eta. Expanding the other variable loses the common body.
theorem actual_eta_argument :
    Derives 0 functionContext (two (.var 3)) U ∧
    Derives 0 functionContext (two (eta 3)) U ∧
    observed functionsFormed (two (.var 3)) (two (eta 3)) = some (8,.etaRight) ∧
    observed functionsFormed (two (eta 3)) (two (.var 3)) = some (8,.etaLeft) ∧
    run 0 16 16 8 functionContext (two (.var 3)) (two (eta 2)) U 8 = some (false,8) := by
  have fn : Derives 0 functionContext (eta 3) endo :=
    .lam (.sort trivial) (.sort trivial) (FunctionEta.fresh_typed (.var 3))
  exact ⟨.app (A := U) (B := U) (.app (B := endo) (.var 1) (.var 3)) (.var 0),.app (A := U) (B := U) (.app (B := endo) (.var 1) fn) (.var 0),
    by decide,by decide,by decide⟩

end Examples
#print axioms neutral_route
#print axioms Route.common_origin
#print axioms Route.strict_result
#print axioms run_neutral_route
#print axioms run_function_path
#print axioms run_native_spine
#print axioms normalized_application
#print axioms run_exposed_spine
#print axioms Examples.actual_strict_argument
#print axioms Examples.actual_eta_argument
end Omega.FormationTyping.NeutralOrigin
