import RuntimeSortCallback
import HeadProgram

namespace Omega.Strengthening.Runtime.HeadMachine
open ArenaGrants StoredGraph HeadReduction
open Omega.DriverFlow.HeadProgram

-- The state threads allocator and helper effects through the whole call.
-- The natural-number budget counts actual contractions. The separate fuel
-- below bounds loop iterations for a finite execution, including frame pops.
structure Operations (σ : Type u) where
  instantiateEmpty : Key → σ → Option Key × σ
  substitute : Key → Key → σ → Option (Key × σ)
  insertApply : Key → Key → σ → Option (Key × σ)

structure PrimitiveReads (read : Reader) (ops : Operations σ) : Prop where
  emptyLevels : ∀ {b s h s'}, ops.instantiateEmpty b s = (some h,s') → h = b
  substitute : ∀ {b x s h s'}, ops.substitute b x s = some (h,s') → PhysicalReplace read b x h
  insert : ∀ {f x s h s'}, ops.insertApply f x s = some (h,s') → read h = some (.apply f x)

inductive Result (σ : Type u) where
  | next (q : State) (budget : Nat) (s : σ)
  | returned (h : Key) (budget : Nat) (s : σ)
  | refused

-- The exit and effect sequence come from the generated routing table. An
-- unsupported sequence has no successful interpretation.
def routeResult (c : Case) (events : List Event) (focus : Key) (frames : List Key)
    (budget : Nat) (s : σ) : Result σ :=
  let (calls,exit) := route c
  if calls != events then .refused else
    match exit with
    | .descend => .next ⟨.descend,focus,frames⟩ budget s
    | .unwind => .next ⟨.unwind,focus,frames⟩ budget s
    | .returned => .returned focus budget s
    | .refused => .refused

def descend (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ)
    (h : Key) (stack : List Key) (budget : Nat) (s : σ) : Result σ :=
  match read h with
  | none => .refused
  | some (.apply f _) => routeResult .application [.push] f (h::stack) budget s
  | some (.variable _) => routeResult .variable [] h stack budget s
  | some (.sort _) => routeResult .sort [] h stack budget s
  | some (.pi ..) => routeResult .pi [] h stack budget s
  | some (.lambda ..) => routeResult .lambda [] h stack budget s
  | some (.constant i) =>
    match ds[i]? with
    | none => routeResult .missing [] h stack budget s
    | some e =>
      if !e.ordinary || e.levelArity != 0 then .refused else
        match e.body with
        | none => routeResult .opaque [] h stack budget s
        | some b =>
          match budget with
          | 0 => routeResult .deltaBudget [.consume] h stack 0 s
          | n+1 =>
            match ops.instantiateEmpty b s with
            | (some out,s') => routeResult .delta [.consume,.instantiate] out stack n s'
            | (none,s') => routeResult .deltaRemap [.consume,.instantiate] h stack n s'

def unwind (read : Reader) (ops : Operations σ) (h : Key)
    (stack : List Key) (budget : Nat) (s : σ) : Result σ :=
  match stack with
  | [] => routeResult .empty [] h [] budget s
  | parent::tail =>
    match read parent, read h with
    | some (.apply old arg), some row =>
      match row with
      | .lambda _ body =>
        match budget with
        | 0 => routeResult .betaBudget [.consume] h tail 0 s
        | n+1 =>
          match ops.substitute body arg s with
          | none => .refused
          | some (out,s') => routeResult .beta [.consume,.substitute] out tail n s'
      | _ =>
        if old = h then routeResult .neutral [.replace] parent tail budget s else
          match ops.insertApply h arg s with
          | none => .refused
          | some (out,s') => routeResult .neutral [.replace] out tail budget s'
    | _,_ => .refused

def step (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ)
    (q : State) (budget : Nat) (s : σ) : Result σ :=
  match q.phase with
  | .descend => descend read ds ops q.focus q.parents budget s
  | .unwind => unwind read ops q.focus q.parents budget s

def evaluate (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ) :
    Nat → State → Nat → σ → Option (Key × Nat × σ)
  | 0,_,_,_ => none
  | n+1,q,budget,s =>
    match step read ds ops q budget s with
    | .refused => none
    | .returned h left last => some (h,left,last)
    | .next q' left mid => evaluate read ds ops n q' left mid

private def Valid (read : Reader) (ds : List DeclarationEntry) (q : State) : Result σ → Prop
  | .refused => True
  | .next q' _ _ => Move read ds q q'
  | .returned h _ _ => q = ⟨.unwind,h,[]⟩

private theorem descend_valid (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ)
    (prim : PrimitiveReads read ops) (h : Key) (stack : List Key) (budget : Nat) (s : σ) :
    Valid read ds ⟨.descend,h,stack⟩ (descend read ds ops h stack budget s) := by
  unfold descend
  cases rh : read h with
  | none => trivial
  | some row =>
    cases row with
    | «variable» => exact .stop (.variable rh)
    | sort => exact .stop (.sort rh)
    | pi => exact .stop (.pi rh)
    | lambda => exact .stop (.lambda rh)
    | apply => exact .down rh
    | constant i =>
      simp only
      cases hit : ds[i]? with
      | none => trivial
      | some e =>
        simp only
        split
        · trivial
        · cases defn : e.body with
          | none => exact .stop (.opaque rh hit defn)
          | some b =>
            simp only
            cases budget with
            | zero => trivial
            | succ n =>
              simp only
              cases call : ops.instantiateEmpty b s with | mk result last =>
                cases result with
                | none => trivial
                | some out =>
                  cases prim.emptyLevels call
                  exact .delta rh hit defn

private theorem unwind_valid (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ)
    (prim : PrimitiveReads read ops) (h : Key) (stack : List Key) (budget : Nat) (s : σ) :
    Valid read ds ⟨.unwind,h,stack⟩ (unwind read ops h stack budget s) := by
  cases stack with
  | nil => rfl
  | cons p tail =>
    simp only [unwind]
    cases rp : read p with
    | none => cases read h <;> trivial
    | some parent =>
      cases parent <;> try (cases read h <;> trivial)
      rename_i old arg
      cases rh : read h with
      | none => trivial
      | some row =>
        have neutral (noLam : ∀ a b, read h ≠ some (.lambda a b)) :
            Valid read ds ⟨.unwind,h,p::tail⟩
              (if old = h then routeResult .neutral [.replace] p tail budget s else
                match ops.insertApply h arg s with
                | none => .refused
                | some (out,last) => routeResult .neutral [.replace] out tail budget last) := by
          split
          · next eq => exact .reuse (eq ▸ rp) noLam
          · next ne =>
            cases call : ops.insertApply h arg s with
            | none => trivial
            | some pair => exact .rebuild rp ne noLam (prim.insert call)
        cases row with
        | lambda dom body =>
          simp only
          cases budget with
          | zero => trivial
          | succ n =>
            simp only
            cases call : ops.substitute body arg s with
            | none => trivial
            | some pair => exact .beta rp rh (prim.substitute call)
        | _ => exact neutral (by intros; simp_all)

theorem evaluate_trace {read : Reader} {ops : Operations σ} (prim : PrimitiveReads read ops)
    (completed : evaluate read ds ops fuel q budget s = some (head,left,last)) :
    Trace read ds q ⟨.unwind,head,[]⟩ := by
  induction fuel generalizing q budget s with
  | zero => simp [evaluate] at completed
  | succ n ih =>
    have valid : Valid read ds q (step read ds ops q budget s) := by
      cases q with | mk mode h stack =>
        cases mode with
        | descend => exact descend_valid read ds ops prim h stack budget s
        | unwind => exact unwind_valid read ds ops prim h stack budget s
    cases result : step read ds ops q budget s with
    | refused => simp [evaluate,result] at completed
    | returned h b t =>
      simp [evaluate,result] at completed
      rw [result] at valid
      obtain ⟨rfl,rfl,rfl⟩ := completed
      exact valid ▸ Trace.done
    | next next b mid =>
      rw [result] at valid
      exact .cons valid (ih (by simpa [evaluate,result] using completed))

def normalize (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ)
    (fuel : Nat) (h : Key) (budget : Nat) (s : σ) :=
  evaluate read ds ops fuel ⟨.descend,h,[]⟩ budget s

theorem returned {read : Reader} {ops : Operations σ} (prim : PrimitiveReads read ops)
    (ok : normalize read ds ops fuel h budget s = some (head,left,last)) :
    Returned read ds h head := evaluate_trace prim ok

-- A successful sort callback reports the state it actually returned. Replaying
-- that call supplies its reduction proof from the primitive heap operations.
structure SortEvidence (read : Reader) (v : View ids) (ops : Operations σ)
    (p : SortCallback.Phases (Nat × σ)) : Prop where
  infer : ∀ {pre ds h s k mid}, projectDeclarations v pre = some ds →
    p.infer pre 0 h s = (some k,mid) → PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h k
  replay : ∀ {pre ds k mid head last}, projectDeclarations v pre = some ds →
    p.normalize pre k mid = (some head,last) →
    ∃ fuel, normalize read pre ops fuel k mid.1 mid.2 = some (head,last.1,last.2)

theorem sort_evidence {read : Reader} {ops : Operations σ} {p : SortCallback.Phases (Nat × σ)}
    (prim : PrimitiveReads read ops) (evidence : SortEvidence read v ops p) :
    SortCallback.Evidence read v p := by
  refine ⟨evidence.infer,?_⟩
  intro pre ds k mid head last packed ok
  obtain ⟨_,completed⟩ := evidence.replay packed ok
  exact returned prim completed

#print axioms sort_evidence
#print axioms evaluate_trace
#print axioms returned
end Omega.Strengthening.Runtime.HeadMachine
