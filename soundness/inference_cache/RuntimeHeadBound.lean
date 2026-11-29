import RuntimeHeadMachine

namespace Omega.Strengthening.Runtime.HeadMachine
open ArenaGrants StoredGraph HeadReduction

private theorem index_le (ids : List Key) (i : Fin ids.length) :
    ids.idxOf ids[i.val] ≤ i.val := by
  induction ids with
  | nil => exact Fin.elim0 i
  | cons k ks ih =>
    refine Fin.cases (motive := fun i : Fin (ks.length+1) => (k::ks).idxOf (k::ks)[i.val] ≤ i.val) (by simp) (fun j => ?_) i
    simp only [Fin.val_succ, List.getElem_cons_succ, List.idxOf_cons]
    split
    · omega
    · simpa using ih j

-- The first occurrence suffices for shared or repeated roots in the physical
-- postorder. Every function of an application occurs strictly earlier.
theorem application_rank {read : Reader} {ids : List Key} {v : View ids} (live : reindex read ids = some v)
    (covers : ∀ {p f x}, read p = some (.apply f x) → p ∈ ids)
    (row : read p = some (.apply f x)) : ids.idxOf f < ids.idxOf p := by
  let i : Fin ids.length := ⟨ids.idxOf p,List.idxOf_lt_length_iff.mpr (covers row)⟩
  have h := physical_row live i
  rw [show ids[i.val] = p from List.getElem_idxOf i.isLt,row] at h
  cases eq : v.row i <;> simp [eq,mapRow] at h
  rename_i fn arg
  rw [h.1]
  exact Nat.lt_of_le_of_lt (index_le ids (widen i fn)) fn.isLt

-- The budget pays for restarting at any focus. A push adds one frame while
-- descending to a lower row. A neutral pop only reduces the stack length.
def remainingWork (ids : List Key) (q : State) (budget : Nat) : Nat :=
  budget * (2 * ids.length + 2) + q.parents.length +
    match q.phase with
    | .descend => 2 * ids.idxOf q.focus + 1
    | .unwind => 0

private def Decreases (ids : List Key) (q : State) (budget : Nat) : Result σ → Prop
  | .next next left _ => remainingWork ids next left < remainingWork ids q budget
  | _ => True

private theorem step_measure {read : Reader} (ds : List DeclarationEntry) (ops : Operations σ)
    (rank : ∀ {h f x}, read h = some (.apply f x) → ids.idxOf f < ids.idxOf h)
    (q : State) (budget : Nat) (s : σ) :
    Decreases ids q budget (step read ds ops q budget s) := by
  rcases q with ⟨phase,h,stack⟩
  cases phase with
  | descend =>
    simp only [step,descend]
    cases rh : read h with
    | none => trivial
    | some row =>
      cases row with
      | apply f x =>
        have := rank rh
        change budget * _ + (stack.length + 1) + (2 * ids.idxOf f + 1) < budget * _ + stack.length + (2 * ids.idxOf h + 1)
        omega
      | constant i =>
        simp only
        cases hit : ds[i]? with
        | none => trivial
        | some e =>
          simp only
          split
          · trivial
          · cases he : e.body with
            | none =>
              change budget * _ + stack.length + 0 < budget * _ + stack.length + (2 * ids.idxOf h + 1)
              omega
            | some b =>
              cases budget with
              | zero => trivial
              | succ budget =>
                simp only
                cases ops.instantiateEmpty b s with | mk output last =>
                  cases output with
                  | none => trivial
                  | some out =>
                    change budget * _ + stack.length + (2 * ids.idxOf out + 1) < (budget+1) * _ + stack.length + (2 * ids.idxOf h + 1)
                    rw [Nat.succ_mul budget (2 * ids.length + 2)]
                    have := List.idxOf_le_length (a:=out) (l:=ids)
                    omega
      | _ =>
        change budget * _ + stack.length + 0 < budget * _ + stack.length + (2 * ids.idxOf h + 1)
        omega
  | unwind =>
    cases stack with
    | nil => trivial
    | cons p tail =>
      simp only [step,unwind]
      cases rp : read p with
      | none => cases read h <;> trivial
      | some parent =>
        cases parent <;> try (cases read h <;> trivial)
        rename_i old arg
        cases rh : read h with
        | none => trivial
        | some row =>
          cases row with
          | lambda a b =>
            cases budget with
            | zero => trivial
            | succ budget =>
              simp only
              cases ops.substitute b arg s with
              | none => trivial
              | some pair =>
                rcases pair with ⟨out,m⟩
                change budget * _ + tail.length + (2 * ids.idxOf out + 1) < (budget+1) * _ + (tail.length+1) + 0
                rw [Nat.succ_mul budget (2 * ids.length + 2)]
                have := List.idxOf_le_length (a:=out) (l:=ids)
                omega
          | _ =>
            simp only
            split
            · change budget * _ + tail.length + 0 < budget * _ + (tail.length+1) + 0
              omega
            · cases ops.insertApply h arg s with
              | none => trivial
              | some pair =>
                rcases pair with ⟨out,m⟩
                change budget * _ + tail.length + 0 < budget * _ + (tail.length+1) + 0
                omega

theorem step_decreases {read : Reader} {ops : Operations σ}
    (rank : ∀ {h f x}, read h = some (.apply f x) → ids.idxOf f < ids.idxOf h)
    (run : step read ds ops q budget s = .next q' left mid) :
    remainingWork ids q' left < remainingWork ids q budget := by
  have down := step_measure ds ops rank q budget s
  rw [run] at down
  exact down

-- Once the measure fits, additional loop iterations cannot change success,
-- refusal, the unused contraction budget, or the final primitive state.
theorem evaluate_stable {read : Reader} (ds : List DeclarationEntry) (ops : Operations σ)
    (rank : ∀ {h f x}, read h = some (.apply f x) → ids.idxOf f < ids.idxOf h)
    (fuel extra : Nat) (q : State) (budget : Nat) (s : σ)
    (enough : remainingWork ids q budget < fuel) :
    evaluate read ds ops (fuel + extra) q budget s = evaluate read ds ops fuel q budget s := by
  induction fuel generalizing q budget s with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_add,evaluate,evaluate]
    cases run : step read ds ops q budget s with
    | refused | returned => rfl
    | next q' b m =>
      have small := step_decreases rank run
      exact ih q' b m (by omega)

private theorem evaluate_extends {read : Reader} {ops : Operations σ}
    (ok : evaluate read ds ops fuel q budget s = some result) (extra : Nat) :
    evaluate read ds ops (fuel + extra) q budget s = some result := by
  induction fuel generalizing q budget s with
  | zero => simp [evaluate] at ok
  | succ n ih =>
    rw [Nat.succ_add,evaluate]
    cases run : step read ds ops q budget s with
    | refused => simp [evaluate,run] at ok
    | returned => simpa [evaluate,run] using ok
    | next => exact ih (by simpa [evaluate,run] using ok)

def normalizeFinite (ids : List Key) (read : Reader) (ds : List DeclarationEntry)
    (ops : Operations σ) (h : Key) (budget : Nat) (s : σ) : Option (Key × Nat × σ) :=
  let q : State := ⟨.descend,h,[]⟩
  evaluate read ds ops (remainingWork ids q budget + 1) q budget s

theorem normalize_finite_iff {read : Reader} {ops : Operations σ}
    (live : reindex read ids = some v)
    (covers : ∀ {p f x}, read p = some (.apply f x) → p ∈ ids) :
    normalizeFinite ids read ds ops h budget s = some result ↔
    ∃ fuel, normalize read ds ops fuel h budget s = some result := by
  let q : State := ⟨.descend,h,[]⟩
  let k := remainingWork ids q budget + 1
  change evaluate read ds ops k q budget s = some result ↔ ∃ fuel, evaluate read ds ops fuel q budget s = some result
  constructor
  · exact fun ok => ⟨k,ok⟩
  · rintro ⟨fuel,ok⟩
    have stable := evaluate_stable ds ops (application_rank live covers) k fuel q budget s
      (by simp [k])
    rw [← stable,Nat.add_comm]
    exact evaluate_extends ok k

-- Count actual calls to step up to the terminal branch. Refusal here can only
-- be constructed by observing .refused, so exhausting replay fuel is excluded.
inductive Finishes (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ) :
    State → Nat → σ → Nat → Option (Key × Nat × σ) → Prop where
  | refused : step read ds ops q b s = .refused → Finishes read ds ops q b s 1 none
  | returned : step read ds ops q b s = .returned h left last →
      Finishes read ds ops q b s 1 (some (h,left,last))
  | next : step read ds ops q b s = .next q' left mid →
      Finishes read ds ops q' left mid n outcome → Finishes read ds ops q b s (n+1) outcome

theorem evaluate_finishes {read : Reader} (ds : List DeclarationEntry) (ops : Operations σ)
    (rank : ∀ {h f x}, read h = some (.apply f x) → ids.idxOf f < ids.idxOf h)
    (fuel : Nat) (q : State) (budget : Nat) (s : σ) (enough : remainingWork ids q budget < fuel) :
    ∃ n ≤ fuel, Finishes read ds ops q budget s n (evaluate read ds ops fuel q budget s) := by
  induction fuel generalizing q budget s with
  | zero => omega
  | succ fuel ih =>
    rw [evaluate]
    cases run : step read ds ops q budget s with
    | refused => exact ⟨1,by omega,.refused run⟩
    | returned => exact ⟨1,by omega,.returned run⟩
    | next q' b mid =>
      have small := step_decreases rank run
      obtain ⟨n,le,finished⟩ := ih q' b mid (by omega)
      exact ⟨n+1,by omega,.next run finished⟩

theorem finite_returned {read : Reader} {ops : Operations σ} (prim : PrimitiveReads read ops)
    (ok : normalizeFinite ids read ds ops h budget s = some (head,left,last)) :
    Returned read ds h head := evaluate_trace prim ok

-- A reader built from the emitted physical rows covers every application it
-- can return, including duplicate roots. Only successful reindexing is needed.
theorem row_rank {rows : List (Key × TermRow Key)} {v : View (rows.map Prod.fst)}
    (live : reindex (fun k => rows.lookup k) (rows.map Prod.fst) = some v)
    {h f x : Key} (app : rows.lookup h = some (.apply f x)) :
    (rows.map Prod.fst).idxOf f < (rows.map Prod.fst).idxOf h := by
  apply application_rank live _ app
  intro p _ _ hit
  obtain ⟨pre,post,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

namespace Example
private def leaf : Key := ⟨4,1⟩
private def inner : Key := ⟨2,2⟩
private def outer : Key := ⟨1,2⟩
private def rows : List (Key × TermRow Key) :=
  [(leaf,.variable 0),(inner,.apply leaf leaf),(outer,.apply inner leaf)]
private def reader : Reader := fun k => rows.lookup k
private def ops : Operations Unit := ⟨fun _ s => (none,s),fun _ _ _ => none,fun _ _ _ => none⟩

-- Two applications sharing a neutral argument need two pushes, a turn,
-- two pops and a return. The empty contraction budget is enough.
example : remainingWork (rows.map Prod.fst) ⟨.descend,outer,[]⟩ 0 + 1 = 6 := by decide
example : normalizeFinite (rows.map Prod.fst) reader [] ops outer 0 () = some (outer,0,()) := by decide
example : normalize reader [] ops 5 outer 0 () = none := by decide

-- A physical self-reference has no earlier function row.
example : let cyclic : List (Key × TermRow Key) := [(outer,.apply outer outer)]
    (reindex (fun k => cyclic.lookup k) (cyclic.map Prod.fst)).isNone := by decide
end Example

#print axioms row_rank
#print axioms evaluate_finishes
#print axioms finite_returned
#print axioms application_rank
#print axioms step_decreases
#print axioms evaluate_stable
#print axioms normalize_finite_iff

end Omega.Strengthening.Runtime.HeadMachine
