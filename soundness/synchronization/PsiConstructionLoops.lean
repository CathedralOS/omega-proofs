import PsiControl

namespace Omega.Synchronization.Compiler.Construction
open Control

namespace TailGroup

-- A copy has one entry block followed by the headers in source group
-- order. A jump to a header represents a tail call, never a local edge.
def header (group : List Nat) (member : Nat) := group.idxOf member + 2

-- The admitted groups are simple cycles in header order, including
-- a one-state self-loop. The last state returns to the first.
def successor (group : List Nat) (member : Nat) : Nat :=
  group.getD (group.idxOf member + 1) (group.headD 0)

def owner (group : List Nat) (block : Nat) : Option Nat :=
  if block < 2 then none else group[block - 2]?

def transfer (group : List Nat) : Site → Option Site
  | .jump _ b => (owner group b).map Site.call
  | _ => none

def internal (group : List Nat) : Site → Bool
  | .call target => group.contains target
  | _ => false

-- The shared console catalog assigns these six slots to output and
-- 8/9 to process exit. No other slot may disappear from the comparison.
def retained (marked : List Nat) : Site → Bool
  | .call target => marked.contains target
  | .slot id false => ![1,2,5,7,11,13].contains id
  | .slot id true => ![8,9].contains id
  | _ => false

def edges : Site → List (Nat × Nat)
  | .jump e b => [(e,b)]
  | .branch e b f c => [(e,b),(f,c)]
  | .cases arms => arms
  | _ => []

-- Branches may rejoin but may not enter a header or jump over the end
-- of the copy. Only an explicit jump can be a tail call.
def blockOK (group : List Nat) (last : Nat) (b : BlockData) : Bool :=
  let localTarget := fun t => group.length + 1 < t && t ≤ last
  (b.sites.dropLast.all fun
    | .localOp | .slot _ false => true
    | .call t => t != 0 && !group.contains t
    | _ => false) &&
  match b.sites.getLast? with
  | some (.jump _ t) => (owner group t).isSome || localTarget t
  | some (.branch _ t _ u) => localTarget t && localTarget u
  | some (.cases arms) => !arms.isEmpty && arms.all (fun a => localTarget a.2)
  | some (.slot id true) => [8,9].contains id
  | some .ret | some .retUnit | some .abort => true
  | _ => false

-- The order of *edges*, not block numbers, increases along each local
-- path. A join can have a lower block number than one of its predecessors.
-- Every edge must end in the same region or be a tail call.
def closed (group : List Nat) (blocks : List BlockData) : Bool :=
  ((blocks.flatMap BlockData.sites).flatMap edges).all fun (e,t) =>
    (owner group t).isSome || blocks.any (fun b => b.id == t &&
      (b.sites.flatMap edges).all (fun a => e < a.1))

-- Collect blocks reached in publication order, then require closure.
-- A join counts once, regardless of how many paths lead to it. A target
-- missed by this single pass rejects the copy in the closure check.
def region (group : List Nat) (body : List BlockData) (member : Nat) : List BlockData :=
  let reached := body.foldl (fun seen b =>
    if seen.contains b.id then
      ((b.sites.flatMap edges).map Prod.snd).filter (· > group.length + 1) ++ seen
    else seen) [header group member]
  body.filter (fun b => reached.contains b.id)

def sites (group : List Nat) (body : List BlockData) (member : Nat) :=
  (region group body member).flatMap BlockData.sites

def exactlyOne {α : Type} (xs : List α) (pick check : α → Bool) : Bool :=
  match xs.filter pick with
  | [x] => check x
  | _ => false

private theorem chosen {α : Type} {xs : List α} {pick check : α → Bool}
    (ok : exactlyOne xs pick check = true) :
    ∃ x ∈ xs, pick x = true ∧ xs.filter pick = [x] ∧ check x = true := by
  unfold exactlyOne at ok
  split at ok
  next x h =>
    have found := List.mem_filter.mp (show x ∈ xs.filter pick by rw [h]; simp)
    exact ⟨x,found.1,found.2,h,ok⟩
  next => contradiction

-- A tail call and a wait in different alternatives can be emitted in
-- either block order. Compare the two projections separately, preserving
-- multiplicity and order within each, and require a single cyclic jump.
def agrees (marked group : List Nat) (member : Nat) (actual source : List Site) : Bool :=
  (source.all fun
    | .call t => marked.contains t
    | .slot 4 false => true
    | _ => false) &&
  decide (source.filter (internal group) = [.call (successor group member)] ∧
    actual.filter (retained marked) = source.filter (fun s => !internal group s) ∧
    actual.filterMap (transfer group) = source.filter (internal group))

def common (ms : List Description) (group : List Nat) : List BlockData :=
  ((ms.find? (fun m => group.contains m.id)).map (fun m => m.blocks.tail)).getD []

def entryOK (group : List Nat) (m : Description) : Bool :=
  match m.blocks.head? with
  | none => false
  | some entry =>
    m.declaration && m.entry == 1 &&
    entry.sites.dropLast.all (fun s => decide (s = .localOp)) &&
    decide (entry.sites.getLast? = some (.jump 1 (header group m.id)))

def copyOK (marked : List Nat) (ms : List Description) (rows : List (Nat × List Site))
    (group : List Nat) (m : Description) : Bool :=
  let body := m.blocks.tail
  let labels := ((m.blocks.flatMap BlockData.sites).flatMap edges).map Prod.fst
  entryOK group m &&
    decide (m.blocks.map BlockData.id = List.range' 1 m.blocks.length ∧
      group.length ≤ body.length ∧ body = common ms group ∧
      labels.Nodup ∧ 0 ∉ labels) &&
    body.all (blockOK group m.blocks.length) &&
    decide ((group.flatMap (region group body)).Perm body) &&
    group.all (fun id => closed group (region group body id) && exactlyOne rows (fun r => r.1 == id)
      (fun r => agrees marked group id (sites group body id) r.2))

end TailGroup
open TailGroup

def loops (marked : List Nat) (ms : List Control.Description)
    (rows : List (Nat × List Control.Site)) (group : List Nat) : Bool :=
  !group.isEmpty && decide group.Nodup && group.all marked.contains &&
    group.all (fun id => exactlyOne ms (fun m => m.id == id) (copyOK marked ms rows group))

-- For every source state in every copy there is a matching row. Regions
-- partition the entire body, including alternatives that never wait.
theorem loops_exact {marked group : List Nat} {ms : List Description}
    {rows : List (Nat × List Site)} (ok : loops marked ms rows group = true)
    {peer id : Nat} (copy : peer ∈ group) (member : id ∈ group) :
    ∃ m ∈ ms, m.id = peer ∧ ms.filter (fun n => n.id == peer) = [m] ∧ entryOK group m = true ∧
      m.blocks.tail = common ms group ∧ (group.flatMap (region group m.blocks.tail)).Perm m.blocks.tail ∧
      closed group (region group m.blocks.tail id) = true ∧
      ∃ source, (id,source) ∈ rows ∧
        source.filter (internal group) = [.call (successor group id)] ∧
        (sites group m.blocks.tail id).filter (retained marked) =
          source.filter (fun s => !internal group s) ∧
        (sites group m.blocks.tail id).filterMap (transfer group) = source.filter (internal group) := by
  simp only [loops, Bool.and_eq_true] at ok
  obtain ⟨m,hm,peerEq,unique,valid⟩ := chosen (List.all_eq_true.mp ok.2 peer copy)
  simp only [copyOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨entry,⟨_,_,same,_⟩⟩,_⟩,partition⟩,all⟩ := valid
  have regionOK := List.all_eq_true.mp all id member
  rw [Bool.and_eq_true] at regionOK
  obtain ⟨⟨r,source⟩,row,ownerEq,_,matchRow⟩ := chosen regionOK.2
  have eq : r = id := eq_of_beq ownerEq
  subst r
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at matchRow
  exact ⟨m,hm,eq_of_beq peerEq,unique,entry,same,partition,regionOK.1,source,row,matchRow.2⟩

-- Every retained instruction and every header jump in any published
-- body (even a dormant branch) belongs to a specific source row.
theorem loops_cover {marked group : List Nat} {ms : List Description}
    {rows : List (Nat × List Site)} (ok : loops marked ms rows group = true)
    {m : Description} (present : m ∈ ms) (copy : m.id ∈ group)
    {b : BlockData} (block : b ∈ m.blocks.tail) :
    ∃ id ∈ group, b ∈ region group m.blocks.tail id ∧
      ∃ source, (id,source) ∈ rows ∧ ∀ site ∈ b.sites,
        (retained marked site = true → site ∈ source) ∧
        (∀ target, transfer group site = some target → target ∈ source) := by
  have unique : ∀ n, ms.filter (fun x => x.id == m.id) = [n] → m = n := by
    intro n h
    apply List.mem_singleton.mp
    rw [← h]
    exact List.mem_filter.mpr ⟨present,by simp⟩
  obtain ⟨n,_,_,one,_,_,partition,_⟩ := loops_exact ok copy copy
  have eq := unique n one
  subst n
  obtain ⟨id,member,here⟩ := List.mem_flatMap.mp (partition.mem_iff.mpr block)
  obtain ⟨n,_,_,one,_,_,_,_,source,row,_,waits,jumps⟩ := loops_exact ok copy member
  have eq := unique n one
  subst n
  refine ⟨id,member,here,source,row,?_⟩
  intro site atSite
  have included : site ∈ sites group m.blocks.tail id :=
    List.mem_flatMap.mpr ⟨b,here,atSite⟩
  constructor
  · intro kept
    have occ := List.mem_filter.mpr ⟨included,kept⟩
    rw [waits] at occ
    exact (List.mem_filter.mp occ).1
  · intro target jump
    have occ := List.mem_filterMap.mpr ⟨site,included,jump⟩
    rw [jumps] at occ
    exact (List.mem_filter.mp occ).1

#print axioms loops_exact
#print axioms loops_cover
end Omega.Synchronization.Compiler.Construction
