import RuntimePrefix
import SignatureProgram

namespace Omega.Strengthening.Runtime.SignatureLoop
open ArenaGrants StoredGraph SignatureProgram

-- The ordinary fragment represents a successful sort result by its projected
-- universe level. Both calls can change the budget, arena and other state.
structure Operations (σ : Type u) where
  inferSort : List DeclarationEntry → Nat → Key → σ → Option Nat × σ
  checkBody : List DeclarationEntry → Nat → Key → Key → σ → Bool × σ

-- At each point request the next call from the compiled table. Unobserved
-- outcomes provisionally permit continuation. Once an outcome is known, use
-- its actual value to select the next call or return the recorded verdict.
private def issue (op : Operations σ) (pre : List DeclarationEntry) (e : DeclarationEntry) :
    Nat → Nat → Bool → Bool → σ → Option (Bool × σ)
  | 0,_,_,_,_ => none
  | fuel+1,index,sortOK,bodyOK,s =>
    let (calls,accepted) := action e.body.isSome sortOK bodyOK
    match calls[index]? with
    | none => some (accepted,s)
    | some .sort =>
      let (level,afterState) := op.inferSort pre e.levelArity e.type s
      issue op pre e fuel (index+1) level.isSome bodyOK afterState
    | some .body => do
      let body ← e.body
      let (ok,afterState) := op.checkBody pre e.levelArity body e.type s
      issue op pre e fuel (index+1) sortOK ok afterState

def row (op : Operations σ) (pre : List DeclarationEntry) (e : DeclarationEntry) (s : σ) :=
  issue op pre e 3 0 true true s

theorem row_schedule (op : Operations σ) (pre : List DeclarationEntry) (e : DeclarationEntry) (s : σ) :
    row op pre e s = some (match op.inferSort pre e.levelArity e.type s with
      | (none,afterState) => (false,afterState)
      | (some _,afterState) => match e.body with
        | none => (true,afterState)
        | some h => op.checkBody pre e.levelArity h e.type afterState) := by
  cases e with | mk ordinary arity ty body =>
    cases body with
    | none =>
      cases sort : op.inferSort pre arity ty s with | mk level afterState =>
        cases level <;> simp [row,issue,action,sort]
    | some h =>
      cases sort : op.inferSort pre arity ty s with | mk level afterState =>
        cases level with
        | none => simp [row,issue,action,sort]
        | some level =>
          cases checked : op.checkBody pre arity h ty afterState with | mk verdict afterBody =>
            cases verdict <;> simp [row,issue,action,sort,checked]

inductive Outcome (σ : Type u)
  | accepted (rows : List DeclarationEntry) (state : σ)
  | rejected (position : Nat) (state : σ)

-- Only ordinary declarations are represented here. A refused callback keeps
-- its outgoing state and reports its position in the complete signature.
def extendSignature (op : Operations σ) (pre : List DeclarationEntry) (added : List DeclarationEntry)
    (s : σ) : Option (Outcome σ) :=
  match added with
  | [] => match step false false with
    | .accept => some (.accepted pre s)
    | .reject => some (.rejected pre.length s)
    | .append => none
  | e :: es => do
    if !e.ordinary then none else
      let (ok,afterState) ← row op pre e s
      match step true ok with
      | .accept => some (.accepted pre afterState)
      | .reject => some (.rejected pre.length afterState)
      | .append => extendSignature op (pre ++ [e]) es afterState

def checkSignature (op : Operations σ) (rows : List DeclarationEntry) (s : σ) :=
  extendSignature op [] rows s

-- A reusable prefix keeps the successful calls that admitted each row at
-- its original position. A new extension may use a fresh effect state.
variable {read : Reader} {ids : List Key} {v : View ids} {rows : List DeclarationEntry}

inductive Accepted (op : Operations σ) : List DeclarationEntry → Prop where
  | empty : Accepted op []
  | append : Accepted op pre → e.ordinary = true → row op pre e s = some (true,afterState) →
      Accepted op (pre ++ [e])

theorem extend_accepted (prior : Accepted op pre)
    (done : extendSignature op pre added s = some (.accepted result last)) :
    result = pre ++ added ∧ Accepted op result := by
  induction added generalizing pre s with
  | nil => simp [extendSignature,step] at done; obtain ⟨rfl,rfl⟩ := done; exact ⟨by simp,prior⟩
  | cons e es ih =>
    cases kind : e.ordinary with
    | false => simp [extendSignature,kind] at done
    | true =>
      cases seen : row op pre e s with
      | none => simp [extendSignature,kind,seen] at done
      | some p =>
        obtain ⟨flag,afterState⟩ := p
        cases flag with
        | false => simp [extendSignature,kind,seen,step] at done
        | true =>
          have tail := ih (Accepted.append prior kind seen) (by simpa [extendSignature,kind,seen,step] using done)
          exact ⟨by simpa using tail.1,tail.2⟩

theorem failure_position (kind : e.ordinary = true) (failed : row op pre e s = some (false,afterState)) :
    extendSignature op pre (e::es) s = some (.rejected pre.length afterState) := by
  simp [extendSignature,kind,failed,step]

-- Expose the executed callbacks at any ordinal without rechecking older rows.
theorem accepted_at (accepted : Accepted op xs) (hit : xs[i]? = some e) :
    ∃ s afterState, row op (xs.take i) e s = some (true,afterState) := by
  induction accepted with
  | empty => simp at hit
  | @append pre current state after prior kind ran ih =>
    by_cases early : i < pre.length
    · rw [List.getElem?_append_left early] at hit
      rw [List.take_append_of_le_length (Nat.le_of_lt early)]
      exact ih hit
    · rw [List.getElem?_append_right (by omega)] at hit
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
      have same : i = pre.length := by simp at bound; omega
      subst i
      simp at hit
      subst e
      simpa using (show ∃ s afterState, row op pre current s = some (true,afterState) from ⟨_,_,ran⟩)

-- Contracts concern the individual successful calls on monomorphic ordinary
-- rows. Their prefix, type handle, body handle and returned sort are fixed.
structure Sound (read : Reader) (v : View ids) (op : Operations σ) : Prop where
  sort : ∀ {pre ds h s l afterState}, projectDeclarations v pre = some ds →
    op.inferSort pre 0 h s = (some l,afterState) → CheckedAt read (signature (v.graph ds)) h (.univ l)
  body : ∀ {pre ds h ty s afterState}, projectDeclarations v pre = some ds →
    op.checkBody pre 0 h ty s = (true,afterState) →
    ∃ T : Tm 0, Reads read ty (erase T) ∧ CheckedAt read (signature (v.graph ds)) h T

private theorem numbered_member (xs : List DeclarationEntry) (m : xs.mapM (numberDecl ids) = some ds)
    (mem : e ∈ xs) : ∃ r, numberDecl ids e = some r := by
  induction xs generalizing ds with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.mapM_cons] at m
    obtain ⟨v,hit,m⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨ys,tail,_⟩ := Option.bind_eq_some_iff.mp m
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ⟨_,hit⟩
    · exact ih tail rest

private theorem row_checked (contracts : Sound read v op) (project : projectDeclarations v pre = some ds)
    (arity : e.levelArity = 0) (done : row op pre e s = some (true,afterState)) :
    DeclarationChecks read (signature (v.graph ds)) e := by
  rw [row_schedule,arity] at done
  cases src : op.inferSort pre 0 e.type s with | mk level middle =>
   cases level with
   | none => simp [src] at done
   | some l =>
    refine ⟨⟨l,contracts.sort project src⟩,?_⟩
    intro h body
    have check : op.checkBody pre 0 h e.type middle = (true,afterState) := by simpa [src,body] using done
    exact contracts.body project check

theorem accepted_prefix_checks (contracts : Sound read v op) (accepted : Accepted op actual)
    (packed : projectDeclarations v actual = some ds) (i : Nat) (e : DeclarationEntry)
    (hit : actual[i]? = some e) : ∃ prefixRows, projectDeclarations v (actual.take i) = some prefixRows ∧
      DeclarationChecks read (signature (v.graph prefixRows)) e := by
  obtain ⟨s,afterState,ran⟩ := accepted_at accepted hit
  obtain ⟨numbered,m,_⟩ := Option.bind_eq_some_iff.mp packed
  obtain ⟨_,entry⟩ := numbered_member actual m (List.mem_of_getElem? hit)
  have p := project_prefix packed i
  exact ⟨_,p,row_checked contracts p (numberDecl_fields entry).2.1 ran⟩

theorem extend_signature_formed (live : reindex read ids = some v) (contracts : Sound read v op)
    (prior : Accepted op pre) (done : extendSignature op pre added s = some (.accepted result last))
    (packed : projectDeclarations v result = some ds) : result = pre ++ added ∧ GoodSig (signature (v.graph ds)) := by
  obtain ⟨allRows,history⟩ := extend_accepted prior done
  exact ⟨allRows,prefix_checks_form_signature live packed (accepted_prefix_checks contracts history packed)⟩

theorem check_signature_formed (live : reindex read ids = some v) (contracts : Sound read v op)
    (done : checkSignature op rows s = some (.accepted result last))
    (packed : projectDeclarations v result = some ds) : result = rows ∧ GoodSig (signature (v.graph ds)) := by
  simpa using extend_signature_formed live contracts .empty done packed

#print axioms row_schedule
#print axioms failure_position
#print axioms extend_accepted
#print axioms accepted_at
#print axioms accepted_prefix_checks
#print axioms extend_signature_formed
#print axioms check_signature_formed
end Omega.Strengthening.Runtime.SignatureLoop
