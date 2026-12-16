import PsiCliLock

namespace Omega.Synchronization.Compiler.CliProduct
open ExitWire CliLock

-- A publication inventory for one Linux CLI. An identity authenticates
-- this layout only. It cannot authorize execution or a provider by itself.
def supplier := "8c5e86323596fcd283e8444e8b233b630a2fcc07c82d9f0f6da2f816a9a5ee3b"

def identity :=
  "8f001b945b962b7c5a6f89a3f0b487f35d5f0613d22cf50c3dcda76c9c796655c655" ++
  "9253ad72c49a185b161cb724fbbdf7977a9fce9e3cea9bd19684e551c2abca10"

-- Absolute record positions for the independent service catalog, in
-- catalog order. Input and time have no entry grants. Process exit is
-- a completion, handled by ExitLinks, never a native syscall lookup.
def locations : List (Nat × Nat) := [
  (304,36476943),(355,36493268),(305,36477244),(347,36490541),(357,36493873),
  (358,36494162),(306,36477472),(307,36477821),(308,36478104),(309,36478387),
  (310,36478679),(311,36478971),(313,36479491),(314,36479737),(312,36479199),
  (315,36480045),(316,36480337),(317,36480590),(318,36480921),(319,36481261),
  (356,36493551),(320,36481583),(373,36501437),(321,36481866),(322,36482149),
  (323,36482418),(324,36482719),(325,36482947),(326,36483175),(327,36483403),
  (328,36483640),(329,36483950),(334,36485487),(380,36505334),(388,36509330)]

-- These declarations occur in the same publication. The two reads lack
-- an entry grant. The remaining two require separate host contracts.
def excluded : List (Nat × Nat × String × Locator) := [
  (333,36485092,"console.omg::LinuxX86ConsoleIo::read",.syscall 0),
  (335,36485882,"console.omg::LinuxX86ConsoleIo::read_slice",.syscall 0),
  (330,36484212,"families/posix/filesystem_adapter.omg::PosixErrno::slot",
    .elf "libc.so.6" "__errno_location" "GLIBC_2.2.5"),
  (345,36489808,"families/posix/filesystem_adapter.omg::PosixCanonicalLibc::resolve",
    .elf "libc.so.6" "realpath" "GLIBC_2.3")]

def methods := CliServices.catalog ++ CliPlan.streams
def slots : List Slot := (locations.map Prod.fst).zip methods

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem roster :
    (slots.map Prod.fst).Nodup ∧ slots.map Prod.snd = methods ∧
    locations.length = methods.length ∧ slots.length = 35 ∧
    ((slots.map Prod.fst) ++ excluded.map Prod.fst).Nodup ∧
    ∀ s ∈ slots, 0 < s.1 ∧ s.1 ≤ 461 ∧ CliPlan.Leaf.syscall s.2 ∈ CliPlan.entry := by
  decide

-- The declared row numbers are coordinates within this exact manifest,
-- never supplied by a dispatcher. Compare indexed names, not substrings.
private def header : Read Identities := do
  let c ← get
  need (c.bytes.extract 0 10 == ("PSIART".toUTF8.push 0 |>.push 0 |>.push 4 |>.push 0)) "version"
  skip 10
  let sem ← word64
  let opt ← word64
  tag 0
  let pub ← word64
  need (35+sem+opt+pub == c.bytes.size && sem == 93896688 && opt == 102) "layout"
  modify fun st => { st with limit := 35+sem }
  for b in "PSITERM".toUTF8.data do tag b.toNat
  tag 0
  need ((← word16) == 325 && (← word16) == 143) "vocabulary"
  tag 1; tag 1
  need ((← word64) == 1) "root"
  let names ← word32
  need (names == 69894) "wrong identity roster"
  modify fun st => { st with names }
  let mut spans := #[]
  for i in [0:names] do
    let n ← word32
    need ((n == 0) == (i == 0)) "empty identifier"
    spans := spans.push ((← get).pos,n)
    skip n
  need ((← get).pos == 24232169) "name extent"
  return spans

private def declarationAt (spans : Identities) (id pos : Nat) : Read CliWire.Requirement := do
  modify fun c => { c with pos }
  need ((← word64) == id) "wrong boundary"
  tag 1
  let start ← get
  digest
  let schema := ServiceWire.keyHex (start.bytes.extract start.pos (start.pos+32))
  let machine ← word32
  ident; ident; table ident
  let call ← word32
  ident; digest
  -- Only the two excluded input declarations are marked may-block.
  tag 0; tag (if id == 333 || id == 335 then 1 else 0); tag 0
  emptyLists 1; tag 0; tag 0
  need ((← word32) == call && (← word32) == machine) "wrong signature"
  return (← ServiceWire.nameAt spans call,schema)

def read : Read (List CliWire.Requirement × Array String) := do
  let spans ← header
  modify fun c => { c with pos := 36366629 }
  need ((← count) == 461) "wrong boundary table"
  let mut reqs := Array.replicate 461 ("","")
  for (id,pos) in locations do
    reqs := reqs.set! (id-1) (← declarationAt spans id pos)
  for (id,pos,_,_) in excluded do
    reqs := reqs.set! (id-1) (← declarationAt spans id pos)
  let mut names := #[]
  for i in [1:spans.size] do names := names.push (← ServiceWire.nameAt spans i)
  return (reqs.toList,names)

def decode? (pub : ByteArray) :=
  (read.run' ⟨pub,0,pub.size,0⟩).toOption

-- Classify the full intersection with the approved Linux lock. This
-- inventory is independent of reachability. It makes no use claim.
def coordinates := slots.map Prod.fst ++ excluded.map Prod.fst

def classify (rows : List Native) (reqs : List CliWire.Requirement) (names : Array String) : Bool :=
  let used := coordinates.filterMap (fun id => reqs[id-1]?.map Prod.fst)
  let shared := (rows.filter fun r => names.contains r.requirement).map Native.requirement
  decide (shared.length = 39 ∧ used.length = 39 ∧ used.Nodup) &&
  shared.all (fun name => used.contains name) &&
  excluded.all fun (id,_,path,loc) =>
    match reqs[id-1]? with
    | none => false
    | some (name,schema) =>
      name.startsWith (ServiceWire.callHead (CliWire.nominal supplier path)) &&
      decide (rows.filter (·.requirement == name) = [⟨name,schema,supplier,loc⟩])

theorem classified {rows reqs names} (ok : classify rows reqs names = true)
    {r} (installed : r ∈ rows) (named : names.contains r.requirement = true) :
    ∃ id ∈ coordinates, ∃ schema, reqs[id-1]? = some (r.requirement,schema) := by
  simp only [classify,Bool.and_eq_true,List.all_eq_true] at ok
  have hit := ok.1.2 _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨installed,named⟩))
  obtain ⟨id,member,matchName⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hit)
  obtain ⟨⟨name,schema⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp matchName
  exact ⟨id,member,schema,eq⟩

def review (pub lock pin : ByteArray) : Bool :=
  decide (pin = SourceDigest.digest lock) &&
  match Manifest.read? pub, decode? pub, CliLock.decode lock with
  | some id, some (reqs,names), some rows =>
    ServiceWire.keyHex (id.semantic ++ id.manifest) == identity &&
    classify rows reqs names && slots.all (bindsFor supplier rows reqs)
  | _,_,_ => false

theorem exact {pub lock pin} (ok : review pub lock pin = true) :
    pin = SourceDigest.digest lock ∧
    ∃ id reqs names rows, Manifest.read? pub = some id ∧
      ServiceWire.keyHex (id.semantic ++ id.manifest) = identity ∧
      decode? pub = some (reqs,names) ∧ CliLock.decode lock = some rows ∧
      classify rows reqs names = true ∧
      ∀ s ∈ slots, ∃ req r, reqs[s.1-1]? = some req ∧ r ∈ rows ∧
        BindsFor supplier r req s.2 ∧ rows.filter (·.requirement == req.1) = [r] := by
  simp only [review,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have hit := ok.2
  split at hit
  · rename_i id reqs names rows manifest parsed recovered
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hit
    exact ⟨id,reqs,names,rows,manifest,hit.1.1,parsed,recovered,hit.1.2,fun _ h => (resolved (hit.2 _ h)).2⟩
  · contradiction

#print axioms roster
#print axioms classified
#print axioms exact
end Omega.Synchronization.Compiler.CliProduct
