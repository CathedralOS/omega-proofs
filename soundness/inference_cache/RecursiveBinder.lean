import BinderExecution

namespace Omega.Strengthening.Runtime.RecursiveBinder
open ArenaGrants StoredGraph OrdinaryInference

abbrev Child (n : Nat) (σ : Type) :=
  List (Fin n) → Key → (Nat × σ) → Option (Key × (Nat × σ))

abbrev Allocate (σ : Type) := TermRow Key → σ → Option (Key × σ)

-- Both the child callback and allocation can be absent from the observed
-- execution. A missing allocation invalidates the shared state. Its dummy
-- handle is never exposed by runAt.
private def call (f : S → Option (A × S)) : EStateM Unit (Option S) A
  | none => .error () none
  | some s =>
    match f s with
    | some (a,after) => .ok a (some after)
    | none => .error () none

def operations (ids : List Key) (read : Reader) (pre : List DeclarationEntry)
    (headOps : HeadMachine.Operations σ) (allocate : Allocate σ) (child : Child ids.length σ) :
    BinderProgram.Operations ids.length (Option (Nat × σ)) Unit where
  infer hs h := call (child hs h)
  expose := BinderExecution.expose ids read pre headOps () (fun _ _ => ())
  allocate row world :=
    match world with
    | some (remaining,s) =>
      match allocate row s with
      | some (k,after) => (k,some (remaining,after))
      | none => (⟨0,0⟩,none)
    | none => (⟨0,0⟩,none)

def runAt (ids : List Key) (read : Reader) (pre : List DeclarationEntry)
    (headOps : HeadMachine.Operations σ) (allocate : Allocate σ) (child : Child ids.length σ)
    (hs : List (Fin ids.length)) (h : Key) (initial : Nat × σ) : Option (Key × (Nat × σ)) := do
  let .ok k final ← BinderProgram.run ids read (operations ids read pre headOps allocate child) h ⟨hs,some initial⟩
    | none
  return (k,← final.world)

variable {ids : List Key} {read : Reader} {pre : List DeclarationEntry} {v : View ids}
  {ds : List (DeclRow (Fin ids.length))} {headOps : HeadMachine.Operations σ}
  {allocate : Allocate σ} {child : Child ids.length σ} {last : Nat × σ}

private theorem child_agrees {f : S → Option (Key × S)} {initial final : Option S}
    (ok : call f initial = .ok k final) : ∃ s after, f s = some (k,after) := by
  cases initial with
  | none => cases ok
  | some s =>
    cases hr : f s with
    | none => simp [call,hr] at ok
    | some pair =>
      obtain ⟨a,after⟩ := pair
      simp [call,hr] at ok
      exact ⟨s,after,ok.1 ▸ hr⟩

-- Every callback is on the recursive child's actual arguments and incoming
-- state. The allocator's readback applies to the final heap produced here.
theorem returned (prim : HeadMachine.PrimitiveReads read headOps)
    (children : ∀ {xs t s result next}, child xs t s = some (result,next) → Observation read v pre ds xs t result)
    (retained : ∀ {row s result after}, allocate row s = some (result,after) → read result = some row)
    (ok : runAt ids read pre headOps allocate child hs h initial = some (k,last)) :
    Observation read v pre ds hs h k ∧
    BinderProgram.run ids read (operations ids read pre headOps allocate child) h ⟨hs,some initial⟩ =
      some (.ok k ⟨hs,some last⟩) := by
  unfold runAt at ok
  cases ran : BinderProgram.run ids read (operations ids read pre headOps allocate child) h ⟨hs,some initial⟩ with
  | none => simp [ran] at ok
  | some result =>
    cases result with
    | error => simp [ran] at ok
    | ok out frame =>
      obtain ⟨xs,next⟩ := frame
      cases next with
      | none => simp [ran] at ok
      | some after =>
        simp [ran] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have facts : BinderExecution.Agrees read v pre ds (operations ids read pre headOps allocate child) out (some after) := by
          constructor
          · intro bindings t s result done childOk
            obtain ⟨_,_,childRun⟩ := child_agrees childOk
            exact children childRun
          · intro bindings t x s i done sortOk
            exact BinderExecution.head_agrees (hs:=bindings) (h:=t) (start:=s) (finish:=done)
              (failed:=()) (notSort:=fun _ _ => ()) prim sortOk
          · intro row prev allocated
            cases prev with
            | none => cases allocated
            | some st =>
              obtain ⟨budget,heap⟩ := st
              cases alloc : allocate row heap with
              | none => simp [operations,alloc] at allocated
              | some pair =>
                obtain ⟨key,arena⟩ := pair
                simp [operations,alloc] at allocated
                exact allocated.1 ▸ retained alloc
        obtain ⟨proof,restored⟩ := BinderExecution.observed facts ran
        change xs = hs at restored
        subst xs
        exact ⟨proof,rfl⟩

theorem observed (prim : HeadMachine.PrimitiveReads read headOps)
    (children : ∀ {xs t s result next}, child xs t s = some (result,next) → Observation read v pre ds xs t result)
    (retained : ∀ {row s result after}, allocate row s = some (result,after) → read result = some row)
    (ok : runAt ids read pre headOps allocate child hs h initial = some (k,last)) :
    Observation read v pre ds hs h k := (returned prim children retained ok).1

#print axioms returned
#print axioms observed
end Omega.Strengthening.Runtime.RecursiveBinder
