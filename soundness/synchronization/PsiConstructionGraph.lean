import PsiConstructionLoops
import PsiConstructionProject
import PsiConstructionSlots

namespace Omega.Synchronization.Compiler.Construction
open Control

abbrev Edges := List (Nat × List Site)

def uniqueId (ws : List WaitName) (test : WaitName → Bool) : Option Nat :=
  match ws.filter test with
  | [w] => some w.id
  | _ => none

def appId (ws : List WaitName) (path : String) :=
  uniqueId ws fun w => w.localOwner && w.path == path

def providerId (ws : List WaitName) (path : String) :=
  uniqueId ws fun w => !w.localOwner && w.path == "console.omg::" ++ path

def WaitDecl.path (d : WaitDecl) := d.file ++ "::" ++ d.name

-- Only these two qualified imports occur at marked sites in this revision.
-- Unqualified targets must have a unique marked definition in this file.
def targetSite (ws : List WaitName) (file call : String) : Option Site := do
  if call == "console::Console::read_byte" then
    guard (file == "input_reader.omg" || file == "alpha_compiler.omg")
    return .slot 4 false
  if call == "reader::read_input" then
    guard (file == "main.omg")
    return .call (← appId ws "input_reader.omg::read_input")
  guard (!(call.contains "::"))
  let id ← uniqueId ws fun w =>
    w.localOwner && w.path.startsWith (file ++ "::") &&
      (w.path.splitOn "::").getLast? == some call
  return .call id

def resolve (ws : List WaitName) (d : WaitDecl) : Option (Nat × List Site) := do
  let id ← appId ws d.path
  return (id, ← d.calls.mapM (targetSite ws d.file))

-- The provider graph includes dormant line and buffer readers. Its
-- names are checked under the locked console owner, never the app owner.
def providerRows (ws : List WaitName) : Option Edges := do
  let id := providerId ws
  let line ← id "LinuxX86Console::read_line"
  let byte ← id "LinuxX86Console::read_byte"
  let buffer ← id "LinuxX86Console::read_stdin_bytes"
  let readLine ← id "console_read_line$specialized$value$18163"
  let readByte ← id "LinuxX86ConsoleBytes::read_byte"
  let readStdin ← id "linux_x86_console_read_stdin_bytes"
  let scan ← id "console_read_line$specialized$value$18163::scan"
  let posix ← id "posix_console_read_byte$specialized$value$18188"
  let retry ← id "linux_x86_console_read_stdin_bytes::retry_read"
  let raw ← id "LinuxX86ConsoleRaw::read"
  let once ← id "linux_x86_console_read_stdin_bytes::read_once"
  return [(line,[.call readLine]), (byte,[.call readByte]), (buffer,[.call readStdin]),
    (readLine,[.call scan]), (readByte,[.call posix]), (readStdin,[.call retry]),
    (scan,[.call readByte]), (posix,[.call raw]), (retry,[.call once]),
    (raw,[.slot 10 false]), (once,[.slot 12 false,.slot 12 false])]

def cycles (ws : List WaitName) : Option (List (List Nat)) :=
  [["alpha_compiler.omg::read_pkt_loop", "alpha_compiler.omg::read_pkt_store",
    "alpha_compiler.omg::read_pkt_next"],
   ["input_reader.omg::copy_stream_range", "input_reader.omg::copy_stream_range::copy_one"],
   ["input_reader.omg::discard_stream_bytes"], ["input_reader.omg::stream_compact"],
   ["input_reader.omg::read_input::rows", "input_reader.omg::read_input::row"],
   ["input_reader.omg::read_input::bytes", "input_reader.omg::read_input::byte"]].mapM
     (List.mapM (appId ws))

def marked (ms : List Description) := (ms.filter Description.declaration).map Description.id

def admissible : Site → Bool
  | .access _ => false
  | .call id => id != 0
  | .slot id false => [1,2,3,4,5,6,7,10,11,12,13].contains id
  | .slot id true => [8,9].contains id
  | _ => true

def projection (ids : List Nat) (m : Description) :=
  (m.blocks.flatMap BlockData.sites).filter (TailGroup.retained ids)

def otherRows (ids : List Nat) (rows : Edges) (groups : List (List Nat)) (m : Description) : Bool :=
  if groups.flatten.contains m.id then true
  else if m.declaration then decide ((m.id,projection ids m) ∈ rows)
  else decide (projection ids m = [])

-- Compare both ways. In particular an extra marked body, call from an
-- unmarked machine, stale declaration flag or unused source row rejects.
def matchesGraph (ds : List WaitDecl) (ws : List WaitName) (ms : List Description)
    (app providers : Edges) (groups : List (List Nat)) : Bool :=
  let ids := marked ms
  decide (appId ws "main.omg::entry_start" = some 1 ∧
    ms.map Description.id = List.range' 1 ms.length ∧
    ws.map WaitName.id = ids ∧ ids.Nodup ∧
    (ds.map WaitDecl.path).Perm ((ws.filter WaitName.localOwner).map WaitName.path) ∧
    ((app ++ providers).map Prod.fst).Perm ids ∧ groups.flatten.Nodup) &&
  groups.all (loops ids ms app) &&
  ms.all (fun m => (m.blocks.flatMap BlockData.sites).all admissible &&
    otherRows ids (app ++ providers) groups m)

def graph (ds : List WaitDecl) (ws : List WaitName) (ms : List Description) : Bool :=
  match ds.mapM (resolve ws), providerRows ws, cycles ws with
  | some app, some providers, some groups => matchesGraph ds ws ms app providers groups
  | _, _, _ => false

def check (p : Project) (pub : ByteArray) (ms : List Description) : Bool :=
  match reviewProject p, audit? pub with
  | some ds, some (f,ws) => graph ds ws ms && slotOwners pub f ms
  | _, _ => false

variable {p : Project} {pub : ByteArray} {ms : List Description}
    {ds : List WaitDecl} {ws : List WaitName} {app providers : Edges} {groups : List (List Nat)}

theorem graph_exact (ok : check p pub ms = true) :
    ∃ ds ws app providers groups,
      reviewProject p = some ds ∧ names? pub = some ws ∧
      ds.mapM (resolve ws) = some app ∧ providerRows ws = some providers ∧
      cycles ws = some groups ∧ matchesGraph ds ws ms app providers groups = true := by
  unfold check at ok
  split at ok
  next ds f ws read audit =>
    have names : names? pub = some ws := by simp [names?,audit]
    replace ok := (Bool.and_eq_true _ _).mp ok |>.1
    unfold graph at ok
    split at ok
    next app providers groups r s g =>
      exact ⟨ds,ws,app,providers,groups,read,names,r,s,g,ok⟩
    next => contradiction
  next => contradiction

theorem slots_exact (ok : check p pub ms = true) :
    ∃ f : NameFrame, f.ReadFrom pub ∧ slotOwners pub f ms = true := by
  unfold check at ok
  split at ok
  next ds f ws read audit =>
    exact ⟨f,(audit_exact audit).1,((Bool.and_eq_true _ _).mp ok).2⟩
  next => contradiction

theorem aligned (ok : matchesGraph ds ws ms app providers groups = true) :
    (appId ws "main.omg::entry_start" = some 1 ∧
     ms.map Description.id = List.range' 1 ms.length ∧
     ws.map WaitName.id = marked ms ∧ (marked ms).Nodup ∧
     (ds.map WaitDecl.path).Perm ((ws.filter WaitName.localOwner).map WaitName.path) ∧
     ((app ++ providers).map Prod.fst).Perm (marked ms) ∧ groups.flatten.Nodup) ∧
    (∀ g ∈ groups, loops (marked ms) ms app g = true) ∧
    ∀ m ∈ ms, (∀ s ∈ m.blocks.flatMap BlockData.sites, admissible s = true) ∧
      otherRows (marked ms) (app ++ providers) groups m = true := by
  simp only [matchesGraph, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

-- One image edge per marked call, in order, with no filtering of
-- unrecognized targets. For cycles the separate region proof recovers
-- the unique local jump that replaces a call.
inductive Paired {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Paired r [] []
  | cons {a b xs ys} : r a b → Paired r xs ys → Paired r (a :: xs) (b :: ys)

private theorem mapPairs {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : Paired (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp at ok
    subst ys
    exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,head,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,done⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj done
    exact .cons head (ih rest)

theorem all_calls (ok : ds.mapM (resolve ws) = some app) :
    Paired (fun d r => appId ws d.path = some r.1 ∧
      Paired (fun name s => targetSite ws d.file name = some s) d.calls r.2) ds app := by
  have same := mapPairs ok
  clear ok
  induction same with
  | nil => exact .nil
  | cons row _ ih =>
    unfold resolve at row
    obtain ⟨id,owner,rest⟩ := Option.bind_eq_some_iff.mp row
    obtain ⟨sites,calls,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    exact .cons ⟨owner,mapPairs calls⟩ ih

theorem machines (ok : matchesGraph ds ws ms app providers groups = true)
    {m : Description} (present : m ∈ ms) (ordinary : m.id ∉ groups.flatten) :
    (m.declaration = true → (m.id,projection (marked ms) m) ∈ app ++ providers) ∧
    (m.declaration = false → ∀ s ∈ m.blocks.flatMap BlockData.sites,
      TailGroup.retained (marked ms) s = false) := by
  have h := ((aligned ok).2.2 m present).2
  simp only [otherRows,List.contains_iff_mem,ite_eq_right ordinary] at h
  cases decl : m.declaration
  · have empty : projection (marked ms) m = [] := by simpa [decl] using h
    refine ⟨by simp,fun _ s hs => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro kept
    have member : s ∈ projection (marked ms) m := List.mem_filter.mpr ⟨hs,kept⟩
    rw [empty] at member
    contradiction
  · refine ⟨fun _ => ?_,by simp⟩
    simpa [decl] using h

#print axioms graph_exact
#print axioms slots_exact
#print axioms aligned
#print axioms all_calls
#print axioms machines
end Omega.Synchronization.Compiler.Construction
