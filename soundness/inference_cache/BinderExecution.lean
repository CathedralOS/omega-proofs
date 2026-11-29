import BinderProgram
import OrdinaryInference

namespace Omega.Strengthening.Runtime.BinderExecution
open ArenaGrants StoredGraph CacheScope.Session BinderProgram OrdinaryInference

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {ops : Operations ids.length S E}

-- Only the operations called by this continuation need witnesses. In
-- particular no operation receives or certifies the parent term.
structure Agrees (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (ops : Operations ids.length S E) (k : Key) (final : S) : Prop where
  child : ∀ {hs h s k next}, ops.infer hs h s = .ok k next → Observation read v pre ds hs h k
  sort : ∀ {hs h x s i next}, ops.expose hs h x s = .ok i next →
    Nonempty (PhysicalBinderWrites.SortReturn read ids pre x i)
  inserted : ∀ {row s}, ops.allocate row s = (k,final) → read k = some row

-- The head machine returns the actual remaining budget and updated shared
-- state. Its failure projection forgets that state. A successfully normalized
-- non-sort still reports the actual head and preserves the remaining state.
def expose (ids : List Key) (read : Reader) (pre : List DeclarationEntry) (ops : HeadMachine.Operations σ)
    (headFailed : E) (notSort : Key → Key → E) (_ : List (Fin ids.length)) (h x : Key) :
    EStateM E (Option (Nat × σ)) Nat
  | none => .error headFailed none
  | some (budget,s) =>
    match HeadMachine.normalizeFinite ids read pre ops x budget s with
    | none => .error headFailed none
    | some (head,left,last) =>
      match read head with
      | some (.sort i) => .ok i (some (left,last))
      | _ => .error (notSort h head) (some (left,last))

theorem head_agrees (prim : HeadMachine.PrimitiveReads read headOps)
    (ok : expose ids read pre headOps failed notSort hs h x start = .ok i finish) :
    Nonempty (PhysicalBinderWrites.SortReturn read ids pre x i) := by
  cases start with
  | none => simp [expose] at ok
  | some st =>
    obtain ⟨budget,s⟩ := st
    cases returned : HeadMachine.normalizeFinite ids read pre headOps x budget s with
    | none => simp [expose,returned] at ok
    | some result =>
      obtain ⟨head,left,last⟩ := result
      cases row : read head with
      | none => simp [expose,returned,row] at ok
      | some r =>
        cases r <;> simp [expose,returned,row] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨⟨_,_,prim,budget,s,head,left,last,returned,row⟩⟩

private theorem pi_done {final : Frame ids.length S} (facts : Agrees read v pre ds ops k final.world) {a : Fin ids.length}
    (subject : read h = some (.pi ids[a.val] b))
    (ok : pi ids ops a b ⟨hs,s⟩ = .ok k final) :
    Observation read v pre ds hs h k ∧ final.bindings = hs := by
  simp only [pi,bind,EStateM.bind,BinderProgram.child,sort,liftWorld,
    depth,push,restore,BinderProgram.insert] at ok
  cases d : ops.infer hs ids[a.val] s with
  | error => simp [d] at ok
  | ok x s1 =>
    cases f : ops.expose hs ids[a.val] x s1 with
    | error => simp [d,f] at ok
    | ok i s2 =>
      cases c : ops.infer (hs ++ [a]) b s2 with
      | error => simp [d,f,c] at ok
      | ok y s3 =>
        cases g : ops.expose (hs ++ [a]) b y s3 with
        | error => simp [d,f,c,g] at ok
        | ok j s4 =>
          obtain ⟨key,last,r⟩ : ∃ k s, ops.allocate (.sort (max i j)) s4 = (k,s) := ⟨_,_,rfl⟩
          simp [d,f,c,g,r] at ok
          obtain ⟨rfl,rfl⟩ := ok
          obtain ⟨first⟩ := facts.sort f
          obtain ⟨second⟩ := facts.sort g
          exact ⟨.pi a subject (facts.child d) first (facts.child c) second (facts.inserted r),rfl⟩

private theorem lambda_done {final : Frame ids.length S} (facts : Agrees read v pre ds ops k final.world) {a : Fin ids.length}
    (subject : read h = some (.lambda ids[a.val] b))
    (ok : BinderProgram.lambda ids ops a b ⟨hs,s⟩ = .ok k final) :
    Observation read v pre ds hs h k ∧ final.bindings = hs := by
  simp only [BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,sort,liftWorld,
    depth,push,restore,BinderProgram.insert] at ok
  cases d : ops.infer hs ids[a.val] s with
  | error => simp [d] at ok
  | ok x s1 =>
    cases f : ops.expose hs ids[a.val] x s1 with
    | error => simp [d,f] at ok
    | ok _ s2 =>
      cases c : ops.infer (hs ++ [a]) b s2 with
      | error => simp [d,f,c] at ok
      | ok y s3 =>
        obtain ⟨key,last,r⟩ : ∃ k s, ops.allocate (.pi ids[a.val] y) s3 = (k,s) := ⟨_,_,rfl⟩
        simp [d,f,c,r] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨first⟩ := facts.sort f
        exact ⟨.lambda a subject (facts.child d) first (facts.child c) (facts.inserted r),rfl⟩

theorem observed {final : Frame ids.length S} (facts : Agrees read v pre ds ops k final.world)
    (ok : run ids read ops h ⟨hs,s⟩ = some (.ok k final)) :
    Observation read v pre ds hs h k ∧ final.bindings = hs := by
  cases row : read h with
  | none => simp [run,row] at ok
  | some r =>
    cases r with
    | pi a b =>
      cases ix : rank ids a with
      | none => simp [run,row,ix] at ok
      | some j =>
        have key := rank_sound ix
        simp [run,row,ix] at ok
        exact pi_done facts (key.symm ▸ row) ok
    | lambda a b =>
      cases ix : rank ids a with
      | none => simp [run,row,ix] at ok
      | some j =>
        have key := rank_sound ix
        simp [run,row,ix] at ok
        exact lambda_done facts (key.symm ▸ row) ok
    | «variable» | constant | sort | apply => simp [run,row] at ok

theorem typed (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    {final : Frame ids.length S} (facts : Agrees read v pre ds ops k final.world) (ctxRead : readBindings (v.graph ds) hs = some ctx)
    (ok : run ids read ops h ⟨hs,s⟩ = some (.ok k final)) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k ∧ final.bindings = hs := by
  obtain ⟨event,bindings⟩ := observed facts ok
  exact ⟨OrdinaryInference.typed live packed event ctxRead,bindings⟩

-- The failed codomain callback exits through Rust's residual branch before
-- truncation. The caller owns a separate immutable prefix. No allocation runs.
theorem refused_codomain (a : Fin ids.length)
    (d : ops.infer hs ids[a.val] s = .ok x s1)
    (f : ops.expose hs ids[a.val] x s1 = .ok i s2)
    (c : ops.infer (hs ++ [a]) b s2 = .ok y s3)
    (bad : ops.expose (hs ++ [a]) b y s3 = .error e final) :
    pi ids ops a b ⟨hs,s⟩ = .error e ⟨hs ++ [a],final⟩ := by
  simp [pi,bind,EStateM.bind,BinderProgram.child,sort,liftWorld,depth,push,d,f,c,bad]

theorem refused_domain (a : Fin ids.length)
    (d : ops.infer hs ids[a.val] s = .ok x s1)
    (bad : ops.expose hs ids[a.val] x s1 = .error e final) :
    pi ids ops a b ⟨hs,s⟩ = .error e ⟨hs,final⟩ ∧
    BinderProgram.lambda ids ops a b ⟨hs,s⟩ = .error e ⟨hs,final⟩ := by
  simp [pi,BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,sort,liftWorld,d,bad]

theorem refused_body_child (a : Fin ids.length)
    (d : ops.infer hs ids[a.val] s = .ok x s1)
    (f : ops.expose hs ids[a.val] x s1 = .ok i s2)
    (bad : ops.infer (hs ++ [a]) b s2 = .error e final) :
    pi ids ops a b ⟨hs,s⟩ = .error e ⟨hs ++ [a],final⟩ ∧
    BinderProgram.lambda ids ops a b ⟨hs,s⟩ = .error e ⟨hs ++ [a],final⟩ := by
  simp [pi,BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,sort,liftWorld,depth,push,d,f,bad]

#print axioms refused_body_child
#print axioms refused_domain
#print axioms refused_codomain
#print axioms head_agrees
#print axioms observed
#print axioms typed
end Omega.Strengthening.Runtime.BinderExecution
