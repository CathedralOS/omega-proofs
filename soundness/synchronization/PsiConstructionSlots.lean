import PsiConstructionNames
import PsiSiteExecution

namespace Omega.Synchronization.Compiler.Construction
open Control

-- Output and exit are deliberately absent from the source marker
-- grammar. A host write can still wait. Check all service instructions,
-- including copied bodies, raw providers and dormant slice methods.
abbrev Port := Nat × Bool
abbrev Holder := Bool × String × List Port

def ports (m : Description) : List Port :=
  (m.blocks.flatMap BlockData.sites).filterMap fun
    | .slot id exit => some (id,exit)
    | _ => none

def readMethod := "console.omg::LinuxX86ConsoleRaw::read"
def writeMethod := "console.omg::LinuxX86ConsoleRaw::write"

def holders : List Holder :=
  [(false,"process_exit.omg::NativeProcessExit::exit_process",[(9,true)]),
   (true,"alpha_compiler.omg::read_pkt_loop",[(4,false),(8,true)]),
   (true,"alpha_compiler.omg::read_pkt_store",[(4,false),(8,true)]),
   (true,"alpha_compiler.omg::read_pkt_next",[(4,false),(8,true)]),
   (true,"alpha_compiler.omg::write_out_tape::walk",[(5,false)]),
   (true,"alpha_compiler.omg::write_out_tape::write_one",[(5,false)]),
   (true,"alpha_compiler.omg::exit_err",[(8,true)]),
   (true,"alpha_compiler.omg::exit_err_ok",[(8,true)]),
   (true,"alpha_compiler.omg::compile_and_publish",[(8,true)]),
   (true,"input.omg::malformed",[(8,true)]),
   (true,"input.omg::capacity_exceeded",[(8,true)]),
   (true,"input.omg::row_word::invalid",[(8,true)]),
   (true,"input_reader.omg::read_byte",[(4,false)]),
   (true,"input_reader.omg::read_byte::truncated",[(8,true)]),
   (true,"input_reader.omg::read_input::end",[(4,false)]),
   (false,readMethod,[(10,false)]), (false,writeMethod,[(11,false)]),
   (false,"console.omg::linux_x86_console_read_stdin_bytes::read_once",[(12,false),(12,false)]),
   (false,"console.omg::linux_x86_console_write_stdout_bytes::write_chunk_with_eintr",[(13,false)])]

def NameFrame.parents (f : NameFrame) (bytes : ByteArray) :=
  (List.range' 1 f.directory.names.length).filterMap (rawName? bytes f)

def holder (bytes : ByteArray) (f : NameFrame) (parents : List WaitName)
    (m : Description) : Option Holder := do
  let w ← rawName? bytes f m.id
  let (d,h) ← f.scope.rows[m.id-1]?
  guard (w.id = m.id ∧ MatchesMachine bytes f parents w m.declaration d h)
  return (w.localOwner,w.path,ports m)

def slotOwners (bytes : ByteArray) (f : NameFrame) (ms : List Description) : Bool :=
  let callers := ms.filter (fun m => !(ports m).isEmpty)
  match callers.mapM (holder bytes f (f.parents bytes)) with
  | none => false
  | some rows => decide (rows.Perm holders)

variable {pub : ByteArray} {f : NameFrame} {ms : List Description}

private theorem found {g : Description → Option Holder} {callers : List Description}
    {rows : List Holder} (ok : callers.mapM g = some rows) {m : Description} (mem : m ∈ callers) :
    ∃ row ∈ rows, g m = some row := by
  induction callers generalizing rows with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨r,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,more,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨r,List.mem_cons_self,head⟩
    obtain ⟨y,member,row⟩ := ih more later
    exact ⟨y,List.mem_cons_of_mem _ member,row⟩

def OwnerAt (pub : ByteArray) (f : NameFrame) (w : WaitName) (flag : Bool) : Prop :=
  ∃ d h, f.scope.rows[w.id-1]? = some (d,h) ∧
    MatchesMachine pub f (f.parents pub) w flag d h

theorem slot_owner (ok : slotOwners pub f ms = true)
    (code : SiteWire.check (some .console) pub ms = true)
    {pc : Cursor.PC} {id : Nat} {exit : Bool}
    (read : SiteWire.instruction (some .console) pub pc = some (.slot id exit)) :
    ∃ m ∈ ms, m.id = pc.machine ∧ (id,exit) ∈ ports m ∧
      ∃ w, w.id = pc.machine ∧ OwnerAt pub f w m.declaration ∧
        (w.localOwner,w.path,ports m) ∈ holders := by
  have raw : SiteWire.decode? (some .console) pub = some ms := of_decide_eq_true code
  rw [SiteWire.instruction,raw] at read
  change SiteWire.lookup ms pc = _ at read
  unfold SiteWire.lookup at read
  obtain ⟨m,owner,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,block,atSite⟩ := Option.bind_eq_some_iff.mp more
  have mem := List.mem_of_find?_eq_some owner
  have machine : m.id = pc.machine := eq_of_beq (List.find?_some (p := fun m : Description => m.id == pc.machine) owner)
  have port : (id,exit) ∈ ports m := List.mem_filterMap.mpr ⟨.slot id exit,
    List.mem_flatMap.mpr ⟨b,List.mem_of_find?_eq_some block,List.mem_of_getElem? atSite⟩,rfl⟩
  have used : (!(ports m).isEmpty) = true := by
    cases h : ports m with
    | nil => rw [h] at port; contradiction
    | cons => rfl
  unfold slotOwners at ok
  dsimp only at ok
  split at ok
  · contradiction
  next rows readRows =>
    obtain ⟨row,member,valid⟩ := found readRows (List.mem_filter.mpr ⟨mem,used⟩)
    have inList := (of_decide_eq_true ok : rows.Perm holders).mem_iff.mp member
    unfold holder at valid
    obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp valid
    obtain ⟨⟨d,h⟩,decl,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,guarded,done⟩ := Option.bind_eq_some_iff.mp rest
    have passed : w.id = m.id ∧ MatchesMachine pub f (f.parents pub) w m.declaration d h := by
      simpa [guard] using guarded
    cases Option.some.inj done
    exact ⟨m,mem,machine,port,w,passed.1.trans machine,⟨d,h,by rw [passed.1]; exact decl,
      passed.2⟩,inList⟩

-- Both grants have descriptor fact four. The read cannot originate at
-- a write method, nor the write at a read method, even in dormant code.
private theorem role_table : ∀ row ∈ holders,
    ((10,false) ∈ row.2.2 → row.1 = false ∧ row.2.1 = readMethod) ∧
    ((11,false) ∈ row.2.2 → row.1 = false ∧ row.2.1 = writeMethod) := by decide

def Endpoint (pub : ByteArray) (pc : Cursor.PC) (id : Nat) : Prop :=
  ∃ f : NameFrame, f.ReadFrom pub ∧ ∃ flag,
    OwnerAt pub f ⟨pc.machine,false,if id = 10 then readMethod else writeMethod⟩ flag

theorem endpoint (frame : f.ReadFrom pub) (ok : slotOwners pub f ms = true)
    (code : SiteWire.check (some .console) pub ms = true)
    {pc : Cursor.PC} {id : Nat} (role : id = 10 ∨ id = 11)
    (read : SiteWire.instruction (some .console) pub pc = some (.slot id false)) :
    Endpoint pub pc id := by
  obtain ⟨m,_,_,port,⟨worker,localOwner,path⟩,machine,owner,mem⟩ := slot_owner ok code read
  refine ⟨f,frame,m.declaration,?_⟩
  have row := role_table _ mem
  change worker = pc.machine at machine
  subst worker
  rcases role with rfl|rfl
  · obtain ⟨rfl,rfl⟩ : localOwner = false ∧ path = readMethod := row.1 port
    exact owner
  · obtain ⟨rfl,rfl⟩ : localOwner = false ∧ path = writeMethod := row.2 port
    exact owner

#print axioms slot_owner
#print axioms endpoint
end Omega.Synchronization.Compiler.Construction
