import PsiCliProduct
import PsiCliNumeric

namespace Omega.Synchronization.Compiler.CliSnapshot
open ExitWire Hosted Hosted.Link

-- This publication has more than 65,536 identities. Keep the ordinary
-- EntryNames reader's bounds. Only the exact CLI header proves the entry,
-- identity count, section sizes and absence of a debug section used here.
def directory? (b : ByteArray) : Option EntryNames.Names := do
  let names ← CliProduct.names? b
  let p := CliProduct.publicationStart
  let .ok n := word64.run' ⟨b,p,b.size,0⟩ | none
  let f : EntryNames.Frame := ⟨1,names.size,p,b.size-p,n⟩
  let (rows,pos) ← EntryNames.metadata? b f
  guard (EntryNames.Valid b f rows pos ∧ rows.length = 10878)
  return ⟨f.entry,rows⟩

theorem ordered {b d} (ok : directory? b = some d) :
    d.entry = 1 ∧ d.names.map Prod.fst = List.range' 1 10878 := by
  unfold directory? at ok
  obtain ⟨spans,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · obtain ⟨⟨rows,pos⟩,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,passed,eq⟩ := Option.bind_eq_some_iff.mp tail
    simp [guard, failure] at passed
    cases Option.some.inj eq
    exact ⟨rfl,passed.1.2.2.2.2.1.trans (by rw [passed.2])⟩
  · contradiction

-- Each reviewed native method has one slot in this publication, including
-- the two ungranted input declarations. A dormant absence is no grant.
-- Graph validation independently rules out any live use of fact 253.
def methods : List (Nat × Nat) :=
  CliProduct.slots.map (fun (id,m) => (id,m.fact)) ++
  CliProduct.mapped.map (fun x => (x.1,4)) ++
  CliProduct.ungranted.map (fun x => (x.1,253))

def matchesMethod (table : Bindings) (m : Nat × Nat) : Bool :=
  match table.filter (fun r => r.1 / 2 == m.1) with
  | [(key,fact,target)] => decide (key = 2*m.1 ∧ target = 0 ∧ (fact = m.2 ∨ fact = 253))
  | _ => false

-- Check in both directions. The two completion IDs are also subject to
-- ExitLinks.check for every individual occurrence.
def host (row : Nat × Nat × Nat) : Bool :=
  let (key,fact,target) := row
  valid key fact target &&
    ([2,3,12,253].contains fact || CliNumeric.rows.contains row ||
      ((key == 2*105+1 || key == 2*164+1) && fact == 5) ||
      methods.any fun m => key == 2*m.1 && fact == m.2)

def dispatch (table : Bindings) : Bool :=
  (CliRuns.installed table && methods.all (matchesMethod table) && table.all host) &&
  decide (CliNumeric.selected table = CliNumeric.rows ∧
    table.filter (fun r => r.2.1 == 12) = CliRuns.slots.map (fun s => (2*s.id,12,0)))

theorem known {t : Bindings} (ok : dispatch t = true) {key fact target}
    (row : (key,fact,target) ∈ t) (external : fact ∉ [2,3,12,253]) :
    (key,fact,target) ∈ CliNumeric.rows ∨
    ((key = 2*105+1 ∨ key = 2*164+1) ∧ fact = 5) ∨
      ∃ m ∈ methods, key = 2*m.1 ∧ fact = m.2 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2 _ row
  simp only [host,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true,beq_iff_eq] at h
  rcases h.2 with ((other | numeric) | exit) | method
  · exact False.elim (external other)
  · exact .inl numeric
  · exact .inr (.inl exit)
  · exact .inr (.inr method)

theorem unique {t : Bindings} (ok : dispatch t = true) {m} (mem : m ∈ methods) :
    t.filter (fun r => r.1 / 2 == m.1) = [(2*m.1,m.2,0)] ∨
    t.filter (fun r => r.1 / 2 == m.1) = [(2*m.1,253,0)] := by
  simp only [dispatch,Bool.and_eq_true,List.all_eq_true] at ok
  have h := ok.1.1.2 m mem
  unfold matchesMethod at h
  split at h
  · rename_i key fact target found
    obtain ⟨rfl,rfl,e⟩ := of_decide_eq_true h
    rcases e with rfl | rfl <;> simp [found]
  · contradiction

def numeric (pub : ByteArray) (table : Bindings) : Bool :=
  match CliProduct.names? pub with
  | some spans => CliNumeric.check pub spans table
  | none => false

-- The receiver pin comes from outside the artifact and the receipt.
-- Keep the exact bytes even after checking the manifest.
def check (pub lock pin receipt : ByteArray) (saved : Receiver.Snapshot)
    (table : Bindings) (ids : List Nat) : Bool :=
  CliProduct.review pub lock pin && dispatch table && numeric pub table &&
  decide (saved.image = pub ∧ saved.identity.size = 66 ∧
    ServiceWire.keyHex saved.identity = CliProduct.identity ∧
    receipt = saved.identity ++ pin) &&
  match directory? pub with
  | none => false
  | some d => decide (ids = d.names.map Prod.fst)

theorem bound {pub lock pin receipt saved table ids}
    (ok : check pub lock pin receipt saved table ids = true) :
    saved.image = pub ∧ pin = SourceDigest.digest lock ∧
    saved.identity.size = 66 ∧ ServiceWire.keyHex saved.identity = CliProduct.identity ∧
    receipt = saved.identity ++ pin ∧ ids = List.range' 1 10878 ∧
    CliProduct.review pub lock pin = true ∧ dispatch table = true ∧
    CliRuns.installed table = true ∧
    ∃ spans, CliProduct.names? pub = some spans ∧ CliNumeric.check pub spans table = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨review,dispatchOk⟩,num⟩,image,idSize,idEq,received⟩,names⟩ := ok
  refine ⟨image,(CliProduct.exact review).1,idSize,idEq,received,?_,review,dispatchOk,
    ?_,?_⟩
  · split at names
    · contradiction
    · rename_i d found
      exact Eq.trans (of_decide_eq_true names) (ordered found).2
  · simp only [dispatch,Bool.and_eq_true] at dispatchOk
    exact dispatchOk.1.1.1
  · unfold numeric at num
    split at num
    · rename_i spans found
      exact ⟨spans,found,num⟩
    · contradiction

#print axioms ordered
#print axioms known
#print axioms unique
#print axioms bound
end Omega.Synchronization.Compiler.CliSnapshot
