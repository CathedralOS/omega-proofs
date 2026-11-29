import RecursiveInference

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph OrdinaryInference
open Omega.DriverFlow

private abbrev Extends {n σ} (small big : Child n σ) :=
  ∀ {hs h st k next}, small hs h st = some (k,next) → big hs h st = some (k,next)

-- The compiled binder programs thread both the saved bindings and the world
-- through each successful child. Composition keeps that entire frame.
private def Preserves (p q : EStateM E S A) : Prop :=
  ∀ {st a next}, p st = .ok a next → q st = .ok a next

private theorem preserves_self (p : EStateM E S A) : Preserves p p := fun ok => ok

private theorem preserves_bind {p q : EStateM E S A} {f g : A → EStateM E S B}
    (first : Preserves p q) (thenDo : ∀ a, Preserves (f a) (g a)) :
    Preserves (p >>= f) (q >>= g) := by
  intro st b last ok
  cases ran : p st with
  | error => simp [bind,EStateM.bind,ran] at ok
  | ok a next =>
    have replay := first ran
    simpa [bind,EStateM.bind,replay] using
      (thenDo a (by simpa [bind,EStateM.bind,ran] using ok) : g a next = .ok b last)

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry} {ops : Operations σ}
  {small big : Child ids.length σ}

-- The binder adapter is private. The change in preserves_child checks this
-- presentation against the imported definition by definitional equality.
private def callback (f : S → Option (A × S)) : EStateM Unit (Option S) A
  | none => .error () none
  | some s => match f s with
    | some (k,next) => .ok k (some next)
    | none => .error () none

private theorem preserves_child (ext : Extends small big) (t : Key) :
    Preserves (BinderProgram.child (RecursiveBinder.operations ids read pre ops.heads (allocate ops) small) t)
      (BinderProgram.child (RecursiveBinder.operations ids read pre ops.heads (allocate ops) big) t) := by
  change Preserves (BinderProgram.liftWorld (fun xs => callback (small xs t)))
    (BinderProgram.liftWorld (fun xs => callback (big xs t)))
  intro frame k next ok
  rcases frame with ⟨xs,_ | st⟩
  · contradiction
  · cases ran : small xs t st with
    | none => simp [BinderProgram.liftWorld,callback,ran] at ok
    | some pair =>
      obtain ⟨key,s⟩ := pair
      simp [BinderProgram.liftWorld,callback,ran] at ok
      simpa [BinderProgram.liftWorld,callback,ext ran] using ok

private theorem binder_extends (ext : Extends small big)
    (done : RecursiveBinder.runAt ids read pre ops.heads (allocate ops) small hs h st = some (k,last)) :
    RecursiveBinder.runAt ids read pre ops.heads (allocate ops) big hs h st = some (k,last) := by
  unfold RecursiveBinder.runAt at *
  obtain ⟨result,selected,finish⟩ := Option.bind_eq_some_iff.mp done
  cases result with
  | error => contradiction
  | ok value frame =>
    refine Option.bind_eq_some_iff.mpr ⟨.ok value frame, ?_, finish⟩
    unfold BinderProgram.run at *
    obtain ⟨row,rr,body⟩ := Option.bind_eq_some_iff.mp selected
    refine Option.bind_eq_some_iff.mpr ⟨row,rr,?_⟩
    cases row <;> try contradiction
    all_goals
      obtain ⟨a,ranked,ok⟩ := Option.bind_eq_some_iff.mp body
      refine Option.bind_eq_some_iff.mpr ⟨a,ranked,?_⟩
      apply congrArg some
      have ok' := Option.some.inj ok
      first
        | apply (show Preserves (BinderProgram.pi _ _ _ _) (BinderProgram.pi _ _ _ _) from ?_) ok'
        | apply (show Preserves (BinderProgram.lambda _ _ _ _) (BinderProgram.lambda _ _ _ _) from ?_) ok'
      first | unfold BinderProgram.pi | unfold BinderProgram.lambda
      repeat' first
        | exact preserves_self _
        | exact preserves_child ext _
        | apply preserves_bind
        | intro

private theorem application_extends (ext : Extends small big)
    (done : applied read ids pre ops small hs h st = some (k,last)) :
    applied read ids pre ops big hs h st = some (k,last) := by
  unfold applied at *
  obtain ⟨⟨result,after⟩,selected,finish⟩ := Option.bind_eq_some_iff.mp done
  cases result <;> try contradiction
  case returned value =>
    refine Option.bind_eq_some_iff.mpr ⟨(.returned value,after), ?_, finish⟩
    unfold Application.runAt at *
    obtain ⟨row,rr,body⟩ := Option.bind_eq_some_iff.mp selected
    refine Option.bind_eq_some_iff.mpr ⟨row,rr,?_⟩
    cases row <;> try contradiction
    case apply f a =>
      let old := Application.operations read ids pre ops.heads (app ids ops small hs)
      let newOps := Application.operations read ids pre ops.heads (app ids ops big hs)
      obtain ⟨F,s₁,head,s₂,D,B,X,s₃,I,s₄,l,s₅,c,s₆,s₇,fn,whnf,pi,pair,arg,dom,sort,ins,cmp,sub⟩ :=
        ApplicationMiss.returned (ops:=old) body
      change ApplicationMiss.run newOps st f a = _
      have fn' : newOps.infer st f = _ := ext fn
      have arg' : newOps.infer s₂ a = _ := ext arg
      have dom' : newOps.infer s₃ D = _ := ext dom
      change newOps.head _ _ = _ at whnf
      change newOps.product _ = _ at pi
      change newOps.pair _ = _ at pair
      change newOps.sort s₄ D I = _ at sort
      change newOps.insert _ _ = _ at ins
      change newOps.compare _ _ _ _ = _ at cmp
      change newOps.replace _ _ _ = _ at sub
      simp [ApplicationMiss.run,fn',whnf,pi,pair,arg',dom',sort,ins,cmp,sub]

theorem dispatch_extends
    (ext : ∀ {hs h st k next}, small hs h st = some (k,next) → big hs h st = some (k,next))
    (done : dispatch read ids pre ops small hs h row st = some (k,last)) :
    dispatch read ids pre ops big hs h row st = some (k,last) := by
  unfold dispatch at *
  obtain ⟨i,ranked,ok⟩ := Option.bind_eq_some_iff.mp done
  refine Option.bind_eq_some_iff.mpr ⟨i,ranked,?_⟩
  cases row <;> first | exact ok | exact binder_extends ext ok | exact application_extends ext ok

theorem step_extends
    (ext : ∀ {hs h st k next}, small hs h st = some (k,next) → big hs h st = some (k,next))
    (done : step read ids pre ops small hs h st = some (k,last)) :
    step read ids pre ops big hs h st = some (k,last) := by
  obtain ⟨row,rr,ok⟩ := Option.bind_eq_some_iff.mp done
  exact Option.bind_eq_some_iff.mpr ⟨row,rr,dispatch_extends ext ok⟩

#print axioms dispatch_extends
#print axioms step_extends
end Omega.Strengthening.Runtime.RecursiveInference
