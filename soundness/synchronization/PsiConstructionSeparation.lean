import PsiConstructionGraph
import PsiSelfPublication

namespace Omega.Synchronization.Compiler.Construction
open Control

-- Canonical published tags, before a receiver binds its service slots.
-- Compare against the ordinary neutral receiver, including dormant code.
def tags (ms : List Description) :=
  ms.flatMap fun m => (Control.inventory m).rows.map Prod.fst

private theorem preimage {xs : List Description} {ys : List Holder} {g : Description → Option Holder}
    (ok : xs.mapM g = some ys) {y : Holder} (present : y ∈ ys) :
    ∃ m ∈ xs, g m = some y := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,tail,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    rcases List.mem_cons.mp present with rfl|later
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨m,mem,h⟩ := ih tail later
    exact ⟨m,List.mem_cons_of_mem _ mem,h⟩

variable {p : Project} {pub : ByteArray} {ms : List Description}

-- Recover a real input operation even if the declaration tag is lost.
-- Conversely the entry declaration suffices if the slot flag is lost.
theorem required_tags (ok : check p pub ms = true) : 38 ∈ tags ms ∧ 121 ∈ tags ms := by
  constructor
  · obtain ⟨f,_,complete⟩ := slots_exact ok
    unfold slotOwners at complete
    dsimp only at complete
    split at complete
    · contradiction
    next rows eq =>
      have here : (false,readMethod,[(10,false)]) ∈ rows :=
        (of_decide_eq_true complete : rows.Perm holders).mem_iff.mpr (by decide)
      obtain ⟨m,mem,row⟩ := preimage eq here
      unfold holder at row
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp row
      obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
      have found : ports m = [(10,false)] := (Prod.mk.inj (Prod.mk.inj (Option.some.inj done)).2).2
      have port : (10,false) ∈ ports m := by rw [found]; simp
      obtain ⟨s,member,read⟩ := List.mem_filterMap.mp port
      have tag : s.row.1 = 38 := by cases s <;> first | rfl | contradiction
      exact List.mem_flatMap.mpr ⟨m,(List.mem_filter.mp mem).1,
        List.mem_map.mpr ⟨s.row,List.mem_append_left _ (List.mem_map_of_mem (f := Site.row) member),tag⟩⟩
  · obtain ⟨ds,ws,_,_,_,_,_,_,_,_,agree⟩ := graph_exact ok
    have ⟨entry,_,ids,_⟩ := (aligned agree).1
    have markedEntry : 1 ∈ marked ms := by
      rw [← ids]
      unfold appId uniqueId at entry
      split at entry
      next w h =>
        have member := (List.mem_filter.mp (show w ∈ ws.filter
          (fun w => w.localOwner && w.path == "main.omg::entry_start") by rw [h]; simp)).1
        exact List.mem_map.mpr ⟨w,member,Option.some.inj entry⟩
      next => contradiction
    obtain ⟨m,mem,_⟩ := List.mem_map.mp markedEntry
    obtain ⟨here,flag⟩ := List.mem_filter.mp mem
    exact List.mem_flatMap.mpr ⟨m,here,List.mem_map.mpr ⟨(121,0),
      by simp [Control.inventory,flag],rfl⟩⟩

-- Changing the row limit or asserting an empty boundary table cannot
-- make the same projection eligible for either neutral admission gate.
theorem needs_service (ok : check p pub ms = true) (limit : Nat) (full slots : Bool)
    {xs : List Nat} (retained : tags ms ⊆ xs) :
    Mandatory.selfHost full slots xs = false ∧ LocalPsi.scanOK limit full slots xs = false := by
  have bad : Mandatory.selfHost full slots xs = false := by
    apply Bool.eq_false_iff.mpr
    intro neutral
    have zero := (Compatibility.absence_iff.mp (Mandatory.neutral_iff.mp neutral).2.2).2.2
    have impossible := zero 38 (retained (required_tags ok).1)
    contradiction
  exact ⟨bad,Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
    (bad.symm.trans (LocalPsi.scan_iff.mp h).1)⟩

theorem no_neutral_copy (ok : check p pub ms = true)
    {r : LocalPsi.Reader} {q : LocalPsi.Request} {out : SelfBytes.Bytes} {count : Nat}
    {image : LocalPsi.Local} (issue : LocalPsi.publish r q out count = some image) :
    ¬ tags ms ⊆ image.catalog.rows := by
  intro retained
  have zero := (Compatibility.absence_iff.mp (LocalPsi.admission issue).2.2.2.2.2.2).2.2
  have impossible := zero 121 (retained (required_tags ok).2)
  contradiction

#print axioms required_tags
#print axioms needs_service
#print axioms no_neutral_copy
end Omega.Synchronization.Compiler.Construction
