import CheckSupport
import CheckCallLog

namespace Omega.DriverFlow.CheckProjection
open CheckFormed CheckCallLog

-- A local primitive may decline a call. Every result it does return must
-- agree with the raw primitive on the result and the entire mapped state.
def Returns (mapState : S → T) (live : S → Prop) (src : Option (A × S)) (dst : Option (A × T)) : Prop :=
  ∀ {a last}, src = some (a,last) → live last ∧ dst = some (a,mapState last)

structure Effects (mapState : S → T) (live : S → Prop) (src : Ops S H L) (dst : Ops T H L) : Prop where
  infer : ∀ {s xs h}, live s → Returns mapState live (src.infer s xs h) (dst.infer (mapState s) xs h)
  sort : ∀ {s xs h k}, live s → Returns mapState live (src.sort s xs h k) (dst.sort (mapState s) xs h k)
  row : ∀ {s}, live s → ∀ h, dst.row (mapState s) h = src.row s h
  head : ∀ {s xs h}, live s → Returns mapState live (src.head s xs h) (dst.head (mapState s) xs h)
  insert : ∀ {s l}, live s → Returns mapState live (src.insert s l) (dst.insert (mapState s) l)
  structural : ∀ {s}, live s → ∀ a d, dst.structural (mapState s) a d = src.structural s a d
  compare : ∀ {s xs a d c}, live s → Returns mapState live (src.compare s xs a d c) (dst.compare (mapState s) xs a d c)

variable {mapState : S → T} {live : S → Prop} {p : Ops S H L} {q : Ops T H L}

private theorem action_returns (fx : Effects mapState live p q) (ok : live s)
    (a : CheckSupport.Action H L) :
    Returns mapState live (a.eval p s) (a.eval q (mapState s)) := by
  cases a with
  | infer => exact fx.infer ok
  | sort => exact fx.sort ok
  | head => exact fx.head ok
  | insert => exact fx.insert ok
  | compare => exact fx.compare ok

theorem run_projected (fx : Effects mapState live p q) (valid : live start)
    (done : run p depth xs w goal start = some (out,last)) :
    live last ∧ run q depth xs w goal (mapState start) = some (out,mapState last) := by
  let R (s : S) (t : T) := live s ∧ t = mapState s
  have readers : CheckSupport.Readers p q R := {
    row := by rintro s _ ⟨ok,rfl⟩; exact fx.row ok
    structural := by rintro s _ ⟨ok,rfl⟩; exact fx.structural ok }
  obtain ⟨calls,ran,replay⟩ := CheckSupport.run_support p done
  have moves (c : CheckSupport.Call S H L) (mem : c ∈ calls) : c.Replays q R := by
    rintro _ ⟨ok,rfl⟩
    obtain ⟨kept,returned⟩ := action_returns fx ok c.action (ran c mem)
    exact ⟨mapState c.after,returned,kept,rfl⟩
  obtain ⟨_,returned,kept,rfl⟩ := replay q R readers moves (mapState start) ⟨valid,rfl⟩
  exact ⟨kept,returned⟩

def mapRecord (mapState : S → T) (r : Record S H) : Record T H :=
  ⟨mapState r.initial,r.bindings,r.term,r.returned,mapState r.final⟩

private def mapLog (mapState : S → T) (st : S × List (Record S H)) : T × List (Record T H) :=
  (mapState st.1,st.2.map (mapRecord mapState))

private def validLog (live : S → Prop) (st : S × List (Record S H)) : Prop :=
  live st.1 ∧ ∀ r ∈ st.2, live r.initial ∧ live r.final

private theorem keep_records {src : Option (A × S)} {dst : Option (A × T)}
    (proof : Returns mapState live src dst) {past : List (Record S H)}
    (old : ∀ r ∈ past, live r.initial ∧ live r.final) :
    Returns (mapLog (H:=H) mapState) (validLog live)
      (src.map fun (a,s) => (a,s,past))
      (dst.map fun (a,t) => (a,t,past.map (mapRecord mapState))) := by
  intro a last done
  obtain ⟨⟨a',s'⟩,returned,same⟩ := Option.map_eq_some_iff.mp done
  cases same
  obtain ⟨kept,raw⟩ := proof returned
  exact ⟨⟨kept,old⟩,by simp [raw,mapLog]⟩

private theorem recorded_effects (fx : Effects mapState live p q) :
    Effects (mapLog (H:=H) mapState) (validLog live) (recorded p) (recorded q) where
  infer := by
    intro st xs h valid a last done
    obtain ⟨s,past⟩ := st
    obtain ⟨⟨k,t⟩,returned,same⟩ := Option.map_eq_some_iff.mp done
    cases same
    obtain ⟨kept,raw⟩ := fx.infer valid.1 returned
    refine ⟨⟨kept,?_⟩,?_⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨valid.1,kept⟩
      · exact valid.2 _ old
    · simp [recorded,mapLog,mapRecord,raw]
  sort := fun valid => keep_records (fx.sort valid.1) valid.2
  head := fun valid => keep_records (fx.head valid.1) valid.2
  insert := fun valid => keep_records (fx.insert valid.1) valid.2
  compare := fun valid => keep_records (fx.compare valid.1) valid.2
  row := fun valid h => fx.row valid.1 h
  structural := fun valid a d => fx.structural valid.1 a d

-- The log returned by check lists calls in their original order. Every
-- inference call retains its bindings, input term and returned handle.
theorem check_projected (fx : Effects mapState live p q) (valid : live start)
    (logged : CheckCallLog.check p depth xs w goal start = some (out,last,records)) :
    live last ∧ CheckCallLog.check q depth xs w goal (mapState start) =
      some (out,mapState last,records.map (mapRecord mapState)) ∧
      ∀ r ∈ records, live r.initial ∧ live r.final := by
  obtain ⟨⟨out',t,back⟩,ran,same⟩ := Option.map_eq_some_iff.mp logged
  cases same
  have init : validLog live (start, ([] : List (Record S H))) := ⟨valid,by simp⟩
  obtain ⟨kept,again⟩ := run_projected (recorded_effects fx) init ran
  change run (recorded q) depth xs w goal (mapState start,[]) =
    some (out,mapState last,back.map (mapRecord mapState)) at again
  refine ⟨kept.1,?_,?_⟩
  · simp [CheckCallLog.check,again,List.map_reverse]
  · intro r mem
    exact kept.2 r (List.mem_reverse.mp mem)

#print axioms run_projected
#print axioms check_projected

end Omega.DriverFlow.CheckProjection
