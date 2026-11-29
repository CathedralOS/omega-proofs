import CheckFormedSound

namespace Omega.Strengthening.Runtime.CheckFormedReachable
open ArenaGrants StoredGraph CacheScope.Session
open Omega.DriverFlow.CheckFormed
open CheckFormedSound (Bound Checked)

-- The ordinary row and reduction contracts are independent of the incoming
-- cache. Inference needs physical typing only when the incoming cache is valid.
structure Effects (read : Reader) (sig : Sig) (ops : Ops S Key Nat) (G : S → Prop) : Prop where
  ordinary : CheckFormedSound.Effects read sig { ops with infer := fun _ _ _ => none }
  inferred {n} {Γ : Ctx n} {xs h st k later} : Bound read xs Γ → G st →
    ops.infer st xs h = some (k,later) → PhysicalTyping read sig ⟨n,Γ⟩ h k ∧ G later
  sorted {n} {Γ : Ctx n} {xs h k st l later} : Bound read xs Γ → G st →
    ops.sort st xs h k = some (l,later) → G later
  head {n} {Γ : Ctx n} {xs h st k later} : Bound read xs Γ → G st →
    ops.head st xs h = some (k,later) → G later
  inserted {st l k later} : G st → ops.insert st l = some (k,later) → G later
  compared {n} {Γ : Ctx n} {xs a d k st later} : Bound read xs Γ → G st →
    ops.compare st xs a d k = some (true,later) → G later

variable {read : Reader} {sig : Sig} {ops : Ops S Key Nat} {G : S → Prop}

-- This proof-only restriction lets the existing independent typing theorem
-- apply. The actual checker continues to call its original operations.
private noncomputable def guarded (G : S → Prop) (ops : Ops S Key Nat) : Ops S Key Nat := by
  classical
  exact {ops with infer := fun st xs h => if G st then ops.infer st xs h else none}

private theorem guarded_infer (valid : G st) :
    (guarded G ops).infer st xs h = ops.infer st xs h := by simp [guarded, valid]

private theorem bind_success (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl

private theorem row_op : (guarded G ops).row = ops.row := rfl
private theorem sort_op : (guarded G ops).sort = ops.sort := rfl
private theorem head_op : (guarded G ops).head = ops.head := rfl
private theorem insert_op : (guarded G ops).insert = ops.insert := rfl
private theorem structural_op : (guarded G ops).structural = ops.structural := rfl
private theorem compare_op : (guarded G ops).compare = ops.compare := rfl

private theorem guarded_effects (e : Effects read sig ops G) :
    CheckFormedSound.Effects read sig (guarded G ops) where
  inferred := by
    intro n Γ xs h st k later ctx hit
    by_cases valid : G st
    · rw [guarded_infer valid] at hit
      exact (e.inferred ctx valid hit).1
    · simp [guarded,valid] at hit
  sorted := e.ordinary.sorted
  inserted := e.ordinary.inserted
  lambda := e.ordinary.lambda
  pi := e.ordinary.pi
  head := e.ordinary.head
  equalRows := e.ordinary.equalRows
  compared := e.ordinary.compared

private def ordinary (ops : Ops S Key Nat) (xs : List Key) (w goal : Key) (l : Nat) (s : S) :
    Option (Outcome Key × S) := do
  let (u,s₁) ← ops.insert s l
  let (k,s₂) ← ops.infer s₁ xs w
  let (answer,s₃) ← ops.compare s₂ xs k goal u
  if answer then return (.checked (xs.take xs.length),s₃) else return (.mismatch goal k,s₃)

private theorem ordinary_run (e : Effects read sig ops G) (ctx : Bound read xs Γ) (start : G st)
    (done : ordinary ops xs w goal l st = some (.checked ys,last)) :
    ordinary (guarded G ops) xs w goal l st = some (.checked ys,last) ∧ G last := by
  obtain ⟨⟨u,s₁⟩,ins,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨k,s₂⟩,inf,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨answer,s₃⟩,comp,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases answer
  · cases rest
  · cases rest
    have first := e.inserted start ins
    have second := (e.inferred ctx first inf).2
    exact ⟨by simp [ordinary,guarded,first,ins,inf,comp],e.compared ctx second comp⟩

-- Recover the same successful path in the restricted operations. The second
-- recursive branch checks the annotation first and uses its physical reading
-- to extend the actual bindings of the body.
private theorem replay {Γ : Ctx n} (e : Effects read sig ops G) (ctx : Bound read xs Γ) (start : G st)
    (done : run ops depth xs w goal st = some (.checked ys,last)) :
    run (guarded G ops) depth xs w goal st = some (.checked ys,last) ∧ G last := by
  induction depth generalizing n xs w goal st ys last with
  | zero => contradiction
  | succ depth ih =>
    obtain ⟨⟨k,s₁⟩,inf,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨l,s₂⟩,sort,rest⟩ := Option.bind_eq_some_iff.mp rest
    have first := (e.inferred ctx start inf).2
    have second := e.sorted ctx first sort
    rw [run,step]
    simp only [guarded_infer start,inf,sort_op,sort,bind_success,row_op,head_op,insert_op,structural_op,compare_op]
    dsimp only at rest
    cases witness : ops.row s₂ w with
    | none => simp [witness] at rest
    | some wr =>
      cases wr with
      | var | const | sort | pi | app =>
        rw [witness] at rest
        exact ordinary_run e ctx second rest
      | lam a b =>
        rw [witness] at rest
        obtain ⟨⟨g,s₃⟩,head,rest⟩ := Option.bind_eq_some_iff.mp rest
        have third := e.head ctx second head
        dsimp only at rest

        simp only [head,bind_success]
        cases product : ops.row s₃ g with
        | none => simp [product] at rest
        | some gr =>
          cases gr with
          | var | const | sort | lam | app =>
            rw [product] at rest
            exact ordinary_run e ctx third rest
          | pi d c =>
            rw [product] at rest
            obtain ⟨⟨dk,s₄⟩,di,rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨⟨dl,s₅⟩,ds,rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨⟨u,s₆⟩,ins,rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨dty,fourth⟩ := e.inferred ctx third di
            have fifth := e.sorted ctx fourth ds
            have sixth := e.inserted fifth ins
            simp only [guarded_infer third,di,ds,ins,bind_success]
            dsimp only at rest
            cases same : ops.structural s₆ a d with
            | true =>
              simp only [same,↓reduceIte] at rest ⊢
              obtain ⟨⟨ans,s₇⟩,comp,rest⟩ := Option.bind_eq_some_iff.mp rest
              cases ans with
              | false => cases rest
              | true =>
                obtain ⟨⟨out,s₈⟩,child,rest⟩ := Option.bind_eq_some_iff.mp rest
                cases out with
                | mismatch => cases rest
                | checked zs =>
                  obtain ⟨D,_,rd,_,_⟩ := dty
                  have bodyCtx := Bound.snoc ctx (e.ordinary.equalRows same rd)
                  obtain ⟨body,valid⟩ := ih bodyCtx (e.compared ctx sixth comp) child
                  cases rest
                  exact ⟨by simp only [comp,bind_success,↓reduceIte,body],valid⟩
            | false =>
              simp only [same,Bool.false_eq_true,↓reduceIte] at rest ⊢
              obtain ⟨⟨ann,sa⟩,call,rest⟩ := Option.bind_eq_some_iff.mp rest
              cases ann with
              | mismatch => cases rest
              | checked az =>
                obtain rfl := restores_scope call
                obtain ⟨annotation,annValid⟩ := ih ctx sixth call
                obtain ⟨A,_,ra,_,_⟩ := CheckFormedSound.checked (guarded_effects e) ctx annotation
                obtain ⟨⟨ans,s₇⟩,comp,rest⟩ := Option.bind_eq_some_iff.mp rest
                cases ans with
                | false => cases rest
                | true =>
                  obtain ⟨⟨out,s₈⟩,child,rest⟩ := Option.bind_eq_some_iff.mp rest
                  cases out with
                  | mismatch => cases rest
                  | checked zs =>
                    obtain ⟨body,valid⟩ := ih (.snoc ctx ra) (e.compared ctx annValid comp) child
                    cases rest
                    exact ⟨by simp only [annotation,comp,body,bind_success,↓reduceIte],valid⟩

theorem checked {Γ : Ctx n} (e : Effects read sig ops G) (ctx : Bound read xs Γ) (start : G st)
    (done : run ops depth xs w goal st = some (.checked ys,last)) : Checked read sig Γ w goal ∧ G last := by
  obtain ⟨same,valid⟩ := replay e ctx start done
  exact ⟨CheckFormedSound.checked (guarded_effects e) ctx same,valid⟩

#print axioms checked
namespace Example

private def key (level : Nat) : Key := ⟨level+1,1⟩
private def missing : Key := ⟨0,0⟩
private def universeRows (h : Key) : Option (TermRow Key) :=
  if h.generation = 1 ∧ 0 < h.slot then some (.sort (h.slot-1)) else none

-- A positive counter identifies a usable state. Zero deliberately returns a
-- missing handle from inference; an unequal comparison also resets it to zero.
private def universeOps : Ops Nat Key Nat where
  infer s _ h := if s = 0 then some (missing,0)
    else if h = key 0 then some (key 1,s+1) else if h = key 1 then some (key 2,s+1) else none
  sort s _ _ k := if k = key 2 then some (2,s+1) else none
  row _ _ := some .sort
  head _ _ _ := none
  insert s l := some (key l,s+1)
  structural _ _ _ := false
  compare s _ a d _ := if a = d then some (true,s+1) else some (false,0)

private abbrev emptySignature : Sig := fun _ => none

private theorem at_level (l : Nat) : universeRows (key l) = some (.sort l) := by simp [universeRows,key]

private theorem exact_term {A B : Tm n} (left : Reads universeRows h (erase A)) (right : Reads universeRows h (erase B)) :
    A = B := Option.some.inj (((scope_exact n _ A).mpr rfl).symm.trans
      ((scope_exact n _ B).mpr (unique_read left right)))

private theorem effects : Effects universeRows emptySignature universeOps (fun s => 0 < s) where
  ordinary := by
    constructor
    · intro _ _ _ _ _ _ _ _ h; cases h
    · intro n Γ X xs h k st l later _ ran rk
      change (if k = key 2 then some (2,st+1) else none) = _ at ran
      split at ran
      · rename_i eq; subst k; cases ran
        cases exact_term (B:=.univ 2) rk (Reads.univ (at_level 2) : Reads universeRows (key 2) (erase (.univ 2 : Tm n)))
        exact .refl
      · contradiction
    · intro st l k later ran; cases ran; exact at_level l
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro n Γ A D st xs a d k later l _ ran _ ra rd
      change (if a = d then some (true,st+1) else some (false,0)) = _ at ran
      split at ran
      · rename_i eq; subst a
        cases exact_term ra rd
        exact ⟨_,.refl,.refl⟩
      · cases ran
  inferred := by
    intro n Γ xs h st k later _ live ran
    simp only [universeOps,Nat.ne_of_gt live,↓reduceIte] at ran
    split at ran
    · rename_i eq; subst h; cases ran
      exact ⟨⟨.univ 0,.univ 1,.univ (at_level 0),.univ (at_level 1),.sort⟩,Nat.zero_lt_succ _⟩
    · split at ran
      · rename_i eq; subst h; cases ran
        exact ⟨⟨.univ 1,.univ 2,.univ (at_level 1),.univ (at_level 2),.sort⟩,Nat.zero_lt_succ _⟩
      · contradiction
  sorted := by
    intro n Γ xs h k st l later _ _ ran
    dsimp [universeOps] at ran
    split at ran <;> cases ran
    exact Nat.zero_lt_succ _
  head := by intro _ _ _ _ _ _ _ _ _ h; cases h
  inserted := by intro _ _ _ _ _ h; cases h; exact Nat.zero_lt_succ _
  compared := by
    intro n Γ xs a d k st later _ _ ran
    dsimp [universeOps] at ran
    split at ran <;> cases ran
    exact Nat.zero_lt_succ _

theorem checks_universe : Checked universeRows emptySignature .empty (key 0) (key 1) ∧ 0 < (6 : Nat) :=
  checked effects .empty (st:=1) (by decide) (depth:=1) (ys:=[]) rfl

theorem mismatch_invalidates : run universeOps 1 [] (key 1) (key 1) 1 = some (.mismatch (key 1) (key 2),0) := rfl

-- The missing result has no physical reading at all; therefore this example
-- cannot satisfy an unconditional inference typing contract.
theorem unreachable_inference : universeOps.infer 0 [] (key 0) = some (missing,0) ∧
    ¬ PhysicalTyping universeRows emptySignature ⟨0,.empty⟩ (key 0) missing := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,_,_,bad,_⟩
  have absent (t : Tree) (r : Reads universeRows missing t) : False := by
    cases r <;> contradiction
  exact absent _ bad

#print axioms checks_universe
#print axioms mismatch_invalidates
#print axioms unreachable_inference
end Example
end Omega.Strengthening.Runtime.CheckFormedReachable
