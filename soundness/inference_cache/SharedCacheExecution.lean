import SharedCacheProgram
import LeafCacheExecution

namespace Omega.Strengthening.Runtime.SharedCache
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles

inductive Execution (ops : LeafCache.Primitives σ) (fresh : Fresh σ ε) (hs : List Key)
    (h : Key) (initial : Table Key) (scope : Nat) (start : σ) : Result σ ε → Prop where
  | hit (lookup : initial (scope,h) = some k) :
      Execution ops fresh hs h initial scope start ⟨scope,start,initial,.hit k⟩
  | stored {next : σ} (miss : initial (scope,h) = none) (row : ops.read h start = some r)
      (done : fresh hs h r initial start = some (.ok child,m,next)) :
      Execution ops fresh hs h initial scope start ⟨scope,next,put m (scope,h) child,.stored child⟩
  | refused {next : σ} (miss : initial (scope,h) = none) (row : ops.read h start = some r)
      (done : fresh hs h r initial start = some (.error e,m,next)) :
      Execution ops fresh hs h initial scope start ⟨scope,next,m,.refused e⟩

theorem execution {scope : Nat} (sel : LeafCache.selectedScope ops hs h s = (scope,start)) :
    run ops fresh hs h initial s = some result ↔ Execution ops fresh hs h initial scope start result := by
  constructor
  · intro ok
    cases look : initial (scope,h) with
    | some k =>
      simp [run,sel,look] at ok
      exact ok ▸ .hit look
    | none =>
      cases row : ops.read h start with
      | none => simp [run,sel,look,row] at ok
      | some r =>
        cases done : fresh hs h r initial start with
        | none => simp [run,sel,look,row,done] at ok
        | some p =>
          obtain ⟨answer,m,next⟩ := p
          cases answer <;> simp [run,sel,look,row,done] at ok
          · exact ok ▸ .refused look row done
          · exact ok ▸ .stored look row done
  · intro record
    cases record with
    | hit look => simp [run,sel,look]
    | stored miss row done | refused miss row done => simp [run,sel,miss,row,done]

/-- This is the single compiled return step. At this point the table is
    the one left by the body, even when a nested query wrote the same key. -/
theorem remember (q : Request Locals Key) (child : Key) (m : Table Key) (tail : List (Slot Locals Key)) :
    Run Compiled.operands Omega.DriverFlow.Compiled.program
      ⟨.inferred child,.memo q :: tail,m⟩ ⟨.inferred child,tail,put m q.key child⟩ [⟨q,child⟩] :=
  .next .start (.record ⟨.frame Omega.DriverFlow.Handles.remember,[],.delivered .inferred⟩ (by decide) rfl)

variable {read : Reader} {ids : List Key} {v : View ids} {ds : List (DeclRow (Fin ids.length))}
  {ops : LeafCache.Primitives σ} {fresh : Fresh σ ε}

def Admitted (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length))) (limit : Nat)
    (scopes : Nat → Option Locals) (q : Request Locals Key) (res : Result σ ε) : Prop :=
  PhysicalHistory v ds (signature (v.graph ds)) limit scopes read res.table ∧
  match res.event with
  | .hit k | .stored k => PhysicalTyping read (signature (v.graph ds)) q.context q.term k ∧ res.table q.key = some k
  | .refused _ => True

/-- Only the miss calls the fresh dispatcher. Its contract establishes history
    for the nested calls and provides the typing of the handle it actually
    returned. A hit obtains its typing from earlier validated writes. -/
theorem checked {hs : List Key} (live : reindex read ids = some v)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (wanted : RecordedRequest v ds limit scopes (LeafCache.request ops hs ctx h s))
    (body : ∀ {scope start r ans childTable next},
      LeafCache.selectedScope ops hs h s = (scope,start) → initial (scope,h) = none →
      ops.read h start = some r → fresh hs h r initial start = some (ans,childTable,next) →
      PhysicalHistory v ds (signature (v.graph ds)) limit scopes read childTable ∧
      match ans with
      | .ok k => RecordedTyping ids read (signature (v.graph ds)) ctx h k
      | .error _ => True)
    (ok : run ops fresh hs h initial s = some res) :
    Admitted read v ds limit scopes (LeafCache.request ops hs ctx h s) res := by
  let q := LeafCache.request ops hs ctx h s
  cases sel : LeafCache.selectedScope ops hs h s with | mk scope start =>
    have key : q.key = (scope,h) := by simpa [q,sel] using LeafCache.selected_key ops hs ctx h s
    cases (execution sel).mp ok with
    | hit lookup =>
      have hit : initial q.key = some _ := key ▸ lookup
      exact ⟨past,arena_handle_return live past wanted (Compiled.hit_path hit) (by intro w hw; contradiction),hit⟩
    | @stored r m k next miss row done =>
      obtain ⟨hist,typed⟩ := body sel miss row done
      have endHistory : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read (put m q.key k) := by
        apply PhysicalHistory.run hist (remember q k m [])
        intro w member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨wanted,typed⟩
      change PhysicalHistory _ _ _ _ _ _ (put m (scope,h) k) ∧ _
      rw [← key]
      exact ⟨endHistory,typed.2,by change put m q.key k q.key = some k; simp [put]⟩
    | refused miss row done => exact ⟨(body sel miss row done).1,trivial⟩

#print axioms execution
#print axioms remember
#print axioms checked
end Omega.Strengthening.Runtime.SharedCache
