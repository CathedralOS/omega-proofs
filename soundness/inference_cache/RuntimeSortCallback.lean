import RuntimeSignatureLoop
import RuntimeHeadReduction
import SortProgram

namespace Omega.Strengthening.Runtime.SortCallback
open ArenaGrants StoredGraph

theorem compiled_route (inferred normalized isSort : Bool) :
    SortProgram.route inferred normalized isSort =
      (if !inferred then ([.infer],.inferFailed)
       else if !normalized then ([.infer,.normalize],.normalizeFailed)
       else ([.infer,.normalize,.inspect],if isSort then .returned else .notSort)) := by
  cases inferred <;> cases normalized <;> cases isSort <;> rfl

structure Phases (σ : Type u) where
  infer : List DeclarationEntry → Nat → Key → σ → Option Key × σ
  normalize : List DeclarationEntry → Key → σ → Option Key × σ

def readLevel (read : Reader) (head : Key) : Option Nat :=
  match read head with
  | some (.sort l) => some l
  | _ => none

-- The compiled outcome at the current observations supplies the next operation.
-- A successful invocation retains the actual inferred and normalized handles.
private def issue (read : Reader) (p : Phases σ) (pre : List DeclarationEntry) (arity : Nat) (h : Key) :
    Nat → Nat → Option Key → Option Key → Option Nat → σ → Option (Option Nat × σ)
  | 0,_,_,_,_,_ => none
  | fuel+1,index,k,head,level,s =>
    let (calls,result) := SortProgram.route k.isSome head.isSome level.isSome
    match calls[index]? with
    | some .infer =>
      let (inferred,mid) := p.infer pre arity h s
      issue read p pre arity h fuel (index+1) inferred head level mid
    | some .normalize => do
      let key ← k
      let (reduced,last) := p.normalize pre key s
      issue read p pre arity h fuel (index+1) k reduced level last
    | some .inspect => do
      let key ← head
      issue read p pre arity h fuel (index+1) k head (readLevel read key) s
    | none => some (if result = .returned then level else none,s)

def run (read : Reader) (p : Phases σ) (pre : List DeclarationEntry) (arity : Nat) (h : Key) (s : σ) :=
  (issue read p pre arity h 4 0 none none none s).getD (none,s)

theorem schedule (read : Reader) (p : Phases σ) (pre : List DeclarationEntry) (arity : Nat) (h : Key) (s : σ) :
    issue read p pre arity h 4 0 none none none s = some (match p.infer pre arity h s with
      | (none,mid) => (none,mid)
      | (some k,mid) => match p.normalize pre k mid with
        | (none,last) => (none,last)
        | (some head,last) => (readLevel read head,last)) := by
  cases hI : p.infer pre arity h s with | mk result mid =>
    cases result with
    | none => simp [issue,SortProgram.route,hI]
    | some k =>
      cases hN : p.normalize pre k mid with | mk reduced last =>
        cases reduced with
        | none => simp [issue,SortProgram.route,hI,hN]
        | some head =>
          cases lv : readLevel read head <;> simp [issue,SortProgram.route,hI,hN,lv]

theorem returns {read : Reader} {p : Phases σ} (ok : run read p pre arity h s = (some level,last)) :
    ∃ k mid head, p.infer pre arity h s = (some k,mid) ∧ p.normalize pre k mid = (some head,last) ∧
      read head = some (.sort level) := by
  unfold run at ok
  rw [schedule] at ok
  cases inf : p.infer pre arity h s with | mk inferred mid =>
    cases inferred with
    | none => simp [inf] at ok
    | some k =>
      cases norm : p.normalize pre k mid with | mk reduced finish =>
        cases reduced with
        | none => simp [inf,norm] at ok
        | some head =>
          simp [inf,norm] at ok
          obtain ⟨lv,rfl⟩ := ok
          refine ⟨k,mid,head,rfl,norm,?_⟩
          unfold readLevel at lv
          split at lv <;> simp_all

variable {read : Reader} {ids : List Key} {v : View ids}

-- The two remaining observations concern the actual result of type inference
-- and the finite reduction performed from that result, in the same prefix.
structure Evidence (read : Reader) (v : View ids) (p : Phases σ) : Prop where
  infer : ∀ {pre ds h s k mid}, projectDeclarations v pre = some ds →
    p.infer pre 0 h s = (some k,mid) → PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h k
  normalize : ∀ {pre ds k mid head last}, projectDeclarations v pre = some ds →
    p.normalize pre k mid = (some head,last) → HeadReduction.Returned read pre k head

def operations (read : Reader) (p : Phases σ)
    (body : List DeclarationEntry → Nat → Key → Key → σ → Bool × σ) : SignatureLoop.Operations σ :=
  ⟨run read p,body⟩

theorem semantic_calls (live : reindex read ids = some v) (observed : Evidence read v p)
    (body : ∀ {pre ds h ty s last}, projectDeclarations v pre = some ds →
      checkBody pre 0 h ty s = (true,last) →
      CheckedHandles read (signature (v.graph ds)) h ty) :
    SignatureLoop.Sound read v (operations read p checkBody) := by
  constructor
  · intro pre ds h s level last packed successful
    obtain ⟨k,mid,head,inf,norm,sort⟩ := returns successful
    exact HeadReduction.sort_checked live packed (observed.infer packed inf) (observed.normalize packed norm) sort
  · exact body

theorem signature_calls (live : reindex read ids = some v) (observed : Evidence read v p)
    (body : ∀ {pre ds h ty s last}, projectDeclarations v pre = some ds →
      checkBody pre 0 h ty s = (true,last) →
      ∃ T : Tm 0, Reads read ty (erase T) ∧ CheckedAt read (signature (v.graph ds)) h T) :
    SignatureLoop.Sound read v (operations read p checkBody) := by
  apply semantic_calls live observed
  intro pre ds h ty s last packed ran
  obtain ⟨_,requested,checked⟩ := body packed ran
  exact checked_handles_from_result requested checked

#print axioms compiled_route
#print axioms schedule
#print axioms returns
#print axioms signature_calls
end Omega.Strengthening.Runtime.SortCallback
