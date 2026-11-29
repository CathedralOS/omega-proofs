import CheckFormedEffects

namespace Omega.Strengthening.Runtime.CheckFormedBound
open ArenaGrants StoredGraph Omega.DriverFlow.CheckFormed

-- Reindexing records both lambda fields at positions strictly before the parent.
-- The positions use the entire generational key, including when a root is repeated.
theorem lambda_rank {read : Reader} {ids : List Key} {v : View ids}
    (live : reindex read ids = some v) (present : w ∈ ids)
    (row : read w = some (.lambda a b)) : ids.idxOf a < ids.idxOf w ∧ ids.idxOf b < ids.idxOf w := by
  let i : Fin ids.length := ⟨ids.idxOf w,List.idxOf_lt_length_iff.mpr present⟩
  have r := physical_row live i
  rw [show ids[i.val] = w from List.getElem_idxOf i.isLt,row] at r
  cases eq : v.row i <;> simp [eq,mapRow] at r
  rename_i dom body
  rw [r.1,r.2]
  exact ⟨Nat.lt_of_le_of_lt (first_index_le ids (widen i dom)) dom.isLt,
    Nat.lt_of_le_of_lt (first_index_le ids (widen i body)) body.isLt⟩

private def Extends (x y : Option α) := ∀ {r}, x = some r → y = some r

private theorem same (x : Option α) : Extends x x := fun h => h

private theorem following {x y : Option α} {f g : α → Option β} (input : Extends x y)
    (body : ∀ v, Extends (f v) (g v)) : Extends (x.bind f) (y.bind g) := by
  intro r ok
  obtain ⟨v,first,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨v,input first,body _ rest⟩

-- Replaying a completed Check needs only the child returns selected by this
-- witness's lambda row, even when goal normalization exposes a different handle.
private theorem step_transfer {p : Ops S H L}
    {child next : List H → H → H → S → Option (Outcome H × S)}
    (children : ∀ {s a b}, p.row s w = some (.lam a b) →
      ∀ {xs h e st result}, h = a ∨ h = b → child xs h e st = some result →
        next xs h e st = some result)
    (done : step p child ctx w goal start = some out) :
    step p next ctx w goal start = some out := by
  suffices Extends (step p child ctx w goal start) (step p next ctx w goal start) from this done
  unfold step
  apply following (same _)
  rintro ⟨_,afterInfer⟩
  apply following (same _)
  rintro ⟨_,afterSort⟩
  dsimp only
  cases rwit : p.row afterSort w with
  | none => exact same _
  | some row =>
    cases row <;> try exact same _
    rename_i a b
    have ann {xs e st} : Extends (child xs a e st) (next xs a e st) :=
      fun h => children rwit (.inl rfl) h
    have body {xs e st} : Extends (child xs b e st) (next xs b e st) :=
      fun h => children rwit (.inr rfl) h
    apply following (same _)
    rintro ⟨head,afterHead⟩
    dsimp only
    cases rpi : p.row afterHead head with
    | none => exact same _
    | some term =>
      cases term <;> try exact same _
      apply following (same _)
      rintro ⟨_,_⟩
      apply following (same _)
      rintro ⟨_,_⟩
      apply following (same _)
      rintro ⟨_,_⟩
      dsimp only
      split
      · apply following (same _)
        rintro ⟨verdict,afterCompare⟩
        dsimp only
        cases verdict <;> try exact same _
        apply following body
        intro result
        exact same _
      · apply following ann
        rintro ⟨outcome,afterAnnotation⟩
        dsimp only
        cases outcome <;> try exact same _
        apply following (same _)
        rintro ⟨verdict,afterCompare⟩
        dsimp only
        cases verdict <;> try exact same _
        apply following body
        intro result
        exact same _

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {core : RecursiveInference.Operations σ}
  {infer : CheckFormedEffects.Infer σ}

-- Only the submitted witness must be in the physical traversal. Its two
-- children are covered by reindexing, independently of the exposed goal.
theorem completed_at (live : reindex read ids = some v) (present : w ∈ ids)
    (enough : ids.idxOf w < limit)
    (done : run (CheckFormedEffects.ops read pre v ds core infer) depth ctx w goal start = some result) :
    run (CheckFormedEffects.ops read pre v ds core infer) limit ctx w goal start = some result := by
  induction depth generalizing limit ctx w goal start result with
  | zero => simp [run] at done
  | succ depth ih =>
    cases limit with
    | zero => omega
    | succ limit =>
      apply step_transfer (done := done)
      intro st a b row xs h e input out field returned
      change (read w).map CheckFormedEffects.row = some (.lam a b) at row
      obtain ⟨r,rw,shape⟩ := Option.map_eq_some_iff.mp row
      have source : read w = some (.lambda a b) := by
        cases r <;> cases shape
        exact rw
      obtain ⟨left,right⟩ := lambda_rank live present source
      have below : ids.idxOf h < ids.idxOf w := field.elim (fun eq => eq ▸ left) (fun eq => eq ▸ right)
      have covered : h ∈ ids := List.idxOf_lt_length_iff.mp
        (Nat.lt_trans below (List.idxOf_lt_length_iff.mpr present))
      exact ih covered (by omega) returned

theorem finite_iff (live : reindex read ids = some v) (present : w ∈ ids) :
    run (CheckFormedEffects.ops read pre v ds core infer) (ids.idxOf w + 1) ctx w goal start = some result ↔
      ∃ depth, run (CheckFormedEffects.ops read pre v ds core infer) depth ctx w goal start = some result := by
  constructor
  · exact fun done => ⟨_,done⟩
  · rintro ⟨_,done⟩
    exact completed_at live present (Nat.lt_succ_self _) done

-- Above the physical bound, the complete Option also agrees, including
-- primitive failures and unsupported comparisons that produce no outcome.
theorem stable (live : reindex read ids = some v) (present : w ∈ ids)
    (left : ids.idxOf w < n) (right : ids.idxOf w < m) :
    run (CheckFormedEffects.ops read pre v ds core infer) n ctx w goal start =
      run (CheckFormedEffects.ops read pre v ds core infer) m ctx w goal start := by
  cases ln : run (CheckFormedEffects.ops read pre v ds core infer) n ctx w goal start with
  | some out => exact (completed_at live present right ln).symm
  | none =>
    cases rm : run (CheckFormedEffects.ops read pre v ds core infer) m ctx w goal start with
    | none => rfl
    | some out =>
      have impossible := completed_at live present left rm
      rw [ln] at impossible
      contradiction

#print axioms lambda_rank
#print axioms completed_at
#print axioms finite_iff
#print axioms stable

end Omega.Strengthening.Runtime.CheckFormedBound
