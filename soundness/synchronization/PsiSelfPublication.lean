import PsiSelfBytes

namespace Omega.Synchronization.Compiler.LocalPsi
open SelfFetch SelfBytes

-- SYNC_SCAN_STATS increments a checked counter for every observation,
-- including the last terminator and otherwise unreachable bodies. A failed
-- scan cannot recover. Only the number of nonzero rows matters here.
def tally (limit : Nat) : List Nat → Nat → Nat → Option (Nat × Nat)
  | [], n, k => some (n,k)
  | tag :: rest, n, k =>
    if n ≥ limit then none
    else if tag = 0 then tally limit rest (n+1) k
    else if k ≥ limit then none
    else tally limit rest (n+1) (k+1)

theorem tally_zero (limit n k last : Nat) (xs : List Nat) :
    tally limit xs n k = some (last,0) ↔
      last = n + xs.length ∧ k = 0 ∧ (xs ≠ [] → last ≤ limit) ∧ ∀ t ∈ xs, t = 0 := by
  induction xs generalizing n k with
  | nil => simp [tally, eq_comm]
  | cons t xs ih =>
    by_cases off : n ≥ limit
    · simp [tally, off]; omega
    by_cases zero : t = 0
    · simp only [tally, ite_eq_right off, ite_eq_left zero, ih, List.length_cons, List.forall_mem_cons]
      cases xs <;> simp [zero] <;> omega
    · by_cases over : k ≥ limit <;> simp [tally, off, zero, over, ih]

def scanOK (limit : Nat) (complete slots : Bool) (xs : List Nat) : Bool :=
  match tally limit xs 0 0 with
  | some (n,0) => complete && n > 0 && !slots
  | _ => false

theorem scan_iff {limit complete slots xs} :
    scanOK limit complete slots xs = true ↔
      Mandatory.selfHost complete slots xs = true ∧ xs.length ≤ limit := by
  rw [Mandatory.neutral_iff, Compatibility.absence_iff]
  constructor
  · unfold scanOK
    split
    next n h =>
      obtain ⟨size,_,room,zero⟩ := (tally_zero ..).mp h
      simp at size
      subst n
      simp at *
      intro done length clear
      have pos := List.length_pos_iff.mp length
      exact ⟨⟨done,clear,pos,zero⟩,room pos⟩
    · simp
  · rintro ⟨⟨rfl,rfl,_,pos,zero⟩,room⟩
    have h : tally limit xs 0 0 = some (xs.length,0) :=
      (tally_zero ..).mpr ⟨by simp,rfl,fun _ => room,zero⟩
    simp [scanOK, h, List.length_pos_iff.mpr pos]

-- These are the closed module reader's outputs. The reader, the origin of
-- all catalog rows and the block/payload decoders remain implementation
-- obligations. The request cannot supply a decoded catalog or an approval.
structure Identity where
  vocabulary : Nat
  fingerprint : Vector UInt8 32
  deriving DecidableEq

structure Request where
  expected : Identity
  entry : Nat
  machines : Nat

structure Catalog where
  marker : Nat
  attached : Bool
  start : Nat
  length : Nat
  identity : Identity
  -- A missing or boundary entry maps to zero.
  entry : Nat
  declarations : Vector Nat 11
  seals : Nat
  matched : Nat
  complete : Bool
  slots : Bool
  globals : List Nat
  bodies : List (Nat × List Nat)
  limit : Nat → Nat

def Catalog.roster (c : Catalog) := c.bodies.map Prod.fst
def Catalog.rows (c : Catalog) := c.globals ++ c.bodies.flatMap Prod.snd

structure Reader where
  decode : Bytes → Option Catalog
  blocks : Blocks
  skip : Skip

structure Local where
  bytes : Bytes
  catalog : Catalog

def Local.semantic (p : Local) : Bytes :=
  (p.bytes.drop p.catalog.start).take p.catalog.length

def Catalog.finished (c : Catalog) : Bool :=
  c.complete && c.seals == c.matched && !c.bodies.isEmpty && c.roster.contains c.entry

def Local.machine (p : Local) (r : Reader) : Image :=
  let c := p.catalog
  ⟨c.roster,c.finished,c.slots,c.rows,blockEntry r.blocks p.semantic,
    read r.skip p.semantic,c.limit⟩

def limit64 := 2^64 - 1

-- Refusal tests in the same order as admit_local_publication. The
-- subtraction guard precedes slicing. No hash substitutes for the bytes.
inductive Test where
  | format | bounds | root | identity | scan
  deriving DecidableEq, Repr

def tests := [Test.format, .bounds, .root, .identity, .scan]

def refuses (q : Request) (n : Nat) (c : Catalog) : Test → Bool
  | .format => c.marker != 4 || !c.attached
  | .bounds => c.start > n || c.length == 0 || c.length > n - c.start
  | .root => q.entry == 0 || c.entry != q.entry || c.bodies.length != q.machines
  | .identity => decide (c.identity ≠ q.expected) || !c.declarations.toList.all (· == 0)
  | .scan => !scanOK limit64 c.finished c.slots c.rows

-- Parse the complete list of refusal branches. These five atoms are a
-- restricted source language, not arbitrary Omega expressions. Their
-- operational interpretation is refuses above. Keep the bounds test before
-- evaluating any slice, and refuse any unrecognized expression or outcome.
def Test.expression : Test → String
  | .format => "summary.sections.marker != |envelope|::PUBLISHED_ARTIFACT_FORMAT_MARKER || !summary.sections.has_publication"
  | .bounds => "start > bytes.length || len == 0 || len > bytes.length - start"
  | .root => "entry == 0 || selected != entry || summary.counts.machine_count != machines"
  | .identity => "!|closed|::psi_identity_eq(@identity, expected) || !local_declarations(@summary.counts)"
  | .scan => "!synchronization_free(@bytes[start..start + len], @summary, @tables)"

def Test.line (t : Test) := t.expression ++ " -> LocalPublication::Refused,"

def parseLine (s : String) := tests.find? (fun t => t.line == s)

def parsePolicy (lines : List String) : Option (List Test) := do
  let ts ← lines.mapM parseLine
  guard (ts = tests)
  return ts

theorem parsed {lines ts} (ok : parsePolicy lines = some ts) :
    ts = tests ∧ lines = tests.map Test.line := by
  have rendered (ss : List String) (xs : List Test) (read : ss.mapM parseLine = some xs) :
      ss = xs.map Test.line := by
    induction ss generalizing xs with
    | nil => simp at read; simp [← read]
    | cons s ss ih =>
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at read
      obtain ⟨x,px,rest,read,rfl⟩ := read
      have line := List.find?_some px
      simp [ih _ read, beq_iff_eq.mp line]
  simp only [parsePolicy, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at ok
  obtain ⟨_,read,_,same,rfl⟩ := ok
  simp [guard,failure] at same
  subst_vars
  exact ⟨rfl,rendered _ _ read⟩

def publishWith (policy : List Test) (r : Reader) (q : Request) (output : Bytes) (written : Nat) : Option Local := do
  guard (0 < written ∧ written ≤ output.length)
  let bytes := output.take written
  let c ← r.decode bytes
  guard (!(policy.any (refuses q bytes.length c)))
  return ⟨bytes,c⟩

def publish := publishWith tests

variable {r : Reader} {q : Request} {output : Bytes} {written : Nat} {p : Local}

structure Valid (r : Reader) (q : Request) (out : Bytes) (n : Nat) (p : Local) : Prop where
  size : 0 < n ∧ n ≤ out.length
  exact : p.bytes = out.take n
  opened : r.decode p.bytes = some p.catalog
  format : p.catalog.marker = 4 ∧ p.catalog.attached = true
  bounds : p.catalog.start ≤ p.bytes.length ∧ p.catalog.length ≠ 0 ∧
    p.catalog.length ≤ p.bytes.length - p.catalog.start
  root : q.entry ≠ 0 ∧ p.catalog.entry = q.entry ∧ p.catalog.bodies.length = q.machines
  identity : p.catalog.identity = q.expected
  localOnly : ∀ i : Fin 11, p.catalog.declarations[i.val] = 0
  gate : Mandatory.selfHost p.catalog.finished p.catalog.slots p.catalog.rows = true
  fits : p.catalog.rows.length ≤ limit64

theorem publication_iff :
    publish r q output written = some p ↔ Valid r q output written p := by
  unfold publish publishWith
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  constructor
  · rintro ⟨_,h,c,read,_,checked,rfl⟩
    simp [guard, failure] at h
    simp [guard, failure, tests, refuses, scan_iff] at checked
    obtain ⟨fmt,pub,start,len,bound,root,entry,count,id,decl,gate,fits⟩ := checked
    exact ⟨h,rfl,read,⟨fmt,pub⟩,by simpa using And.intro start (And.intro len bound),
      ⟨root,entry,count⟩,id,fun i => decl i i.isLt,gate,fits⟩
  · intro h
    have valid := h.opened
    rw [h.exact] at valid
    refine ⟨(),by simp [guard,h.size],p.catalog,valid,(),?_,?_⟩
    · rw [← h.exact]
      simp [guard,tests,refuses,scan_iff,h.format,h.bounds,h.root,h.identity,h.gate,h.fits]
      exact fun i hi => h.localOnly ⟨i,hi⟩
    · simp [← h.exact]


theorem interpreted {lines ts} (ok : parsePolicy lines = some ts) :
    publishWith ts r q output written = some p ↔ Valid r q output written p := by
  rw [(parsed ok).1]
  exact publication_iff

-- Extract the interpreter image from the immutable semantic slice. This
-- binds both header replay and instruction fetch, without any assumption
-- that the fingerprint is collision free.
theorem admission (ok : publish r q output written = some p) :
    p.bytes.length = written ∧ p.semantic.length = p.catalog.length ∧
    q.entry ∈ p.catalog.roster ∧ p.catalog.seals = p.catalog.matched ∧
    p.catalog.complete = true ∧ p.catalog.slots = false ∧
    Compatibility.check (Compatibility.summarize p.catalog.rows) p.catalog.rows = true := by
  have h := publication_iff.mp ok
  have ⟨done,empty,checked⟩ := Mandatory.neutral_iff.mp h.gate
  simp [Catalog.finished, h.root.2.1] at done
  refine ⟨by rw [h.exact,List.length_take,Nat.min_eq_left h.size.2],?_,done.2,done.1.1.2,
    done.1.1.1,empty,checked⟩
  simp [Local.semantic, Nat.min_eq_left h.bounds.2.2]

-- Compare independently projected Rust rows, not compiler verdicts.
-- Agreement means row-by-row tags, including all dormant bodies and
-- globals. No projection agreement is assumed across arbitrary lowerings.
theorem typed_neutral (ok : publish r q output written = some p)
    {xs : List NativeInput.Input} (same : xs.map NativeInput.tag = p.catalog.rows) :
    xs ≠ [] ∧ ∀ x ∈ xs, x = .other 0 := by
  have neutral := (admission ok).2.2.2.2.2.2
  rw [← same] at neutral
  have ⟨_,nonempty,all⟩ := Compatibility.absence_iff.mp neutral
  refine ⟨by simpa using nonempty,?_⟩
  intro x mem
  have h := all _ (List.mem_map_of_mem mem)
  cases x with
  | other t => exact congrArg _ (UInt8.toNat_inj.mp h)
  | atomic a => cases a <;> contradiction
  | _ => contradiction

theorem shared (ok : publish r q output written = some p)
    {xs : List NativeInput.Input} (same : xs.map NativeInput.tag = p.catalog.rows)
    (decls : Mandatory.Declarations) (env : Serial.Environment) :
    Mandatory.publish decls xs = true ∧ Mandatory.screen decls xs = true ∧
    Serial.accepts (xs.map NativeInput.tag) (xs.map NativeInput.localRow) = true ∧
    ∀ s, Serial.Reachable env (xs.map NativeInput.localRow) s →
      s ≠ .internal ∧ s ≠ .reentered := by
  have ⟨nonempty,all⟩ := typed_neutral ok same
  have allowed : Mandatory.screen decls xs = true := by
    apply Mandatory.screen_iff.mpr
    intro x mem
    rw [all x mem]
    rfl
  have prepared : Mandatory.publish decls xs = true := by
    apply List.all_eq_true.mpr
    intro x mem
    rw [all x mem]
    rfl
  have localOnly : xs.all NativeInput.independent = true := by
    apply List.all_eq_true.mpr
    intro x mem
    rw [all x mem]
    rfl
  have first := Mandatory.refines allowed
  exact ⟨prepared,allowed,NativeInput.local_check nonempty first localOnly,
    fun _ path => NativeInput.local_safe nonempty first localOnly env path⟩

theorem dormant {id rows tag} (ok : publish r q output written = some p)
    (body : (id, rows) ∈ p.catalog.bodies) (mem : tag ∈ rows) : tag = 0 := by
  have h := (Compatibility.absence_iff.mp (admission ok).2.2.2.2.2.2).2.2
  exact h tag (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,body,mem⟩))

theorem no_blocked_group (ok : publish r q output written = some p) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness p.catalog.rows blocked :=
  Mandatory.no_blocked_group (publication_iff.mp ok).gate blocked

-- A successful publication supplies the launch gate. Starting the program
-- additionally requires an indexable entry block. A decoder failure or
-- invalid entry cannot start the interpreter.
theorem launch (ok : publish r q output written = some p) {pc : PC}
    (owner : pc.owner = q.entry)
    (entry : (p.machine r).entry pc.owner pc.block = some (pc.offset,pc.left))
    (index : scan (p.machine r) pc.left pc = true) :
    Reach (p.machine r) [pc] := by
  have root := (admission ok).2.2.1
  rw [← owner] at root
  exact .launch (publication_iff.mp ok).gate ⟨root,entry,index⟩

theorem all_dispatches (ok : publish r q output written = some p) {pc rest site}
    (path : Reach (p.machine r) (pc :: rest))
    (step : dispatch (p.machine r) pc = some site) :
    p.bytes = output.take written ∧
    maySync (pc.left == 0) site = false ∧
    (calls (pc.left == 0) site = true → ∃ m ∈ p.catalog.roster, site.callee = some m) ∧
    ∃ offset tag, pc.offset ≤ offset ∧ offset < site.stop ∧
      p.semantic[offset]? = some tag ∧ tag.toNat = site.tag ∧
      site.stop ≤ p.catalog.length := by
  have ⟨_,_,pure,localCall⟩ := no_escape path step
  obtain ⟨t,x,e,lo,hi,_,tag,same,_,_,stop,_,endPos,_⟩ :=
    SelfBytes.bound (p := p.machine r) (k := r.skip) (b := p.semantic) step
  rw [(admission ok).2.1] at endPos
  exact ⟨(publication_iff.mp ok).exact,pure,localCall,t,x,lo,by omega,tag,same,endPos⟩

theorem saved_frames (ok : publish r q output written = some p) {stack pc}
    (path : Reach (p.machine r) stack) (mem : pc ∈ stack) :
    p.catalog.identity = q.expected ∧ ∃ i j n,
      r.blocks.locate pc.owner pc.block = some i ∧ readId p.semantic i = some pc.block ∧
      i+8 ≤ j ∧ r.blocks.params p.semantic pc.owner pc.block (i+8) = some j ∧
      little p.semantic j 4 = some n ∧ r.blocks.bind p.semantic pc.owner pc.block (i+8) = some (j+4,n) ∧
      pc.left ≤ n ∧ replay (p.machine r) (n-pc.left) ⟨pc.owner,pc.block,j+4,n⟩ = some pc :=
  ⟨(publication_iff.mp ok).identity,
    SelfBytes.frame (p := p.machine r) (d := r.blocks) (k := r.skip) (b := p.semantic) path mem⟩

-- A block with no operations and a unit return. This is a decoder fixture,
-- not an encoding of an entire PSIART file. Demonstrate nonempty reach.
private def sample : Bytes := [10] ++ List.replicate 27 0 ++ [13,0]
private def ident : Identity := ⟨143,Vector.replicate 32 0⟩
private def request : Request := ⟨ident,1,1⟩
private def catalog : Catalog :=
  ⟨4,true,0,30,ident,1,Vector.replicate 11 0,0,0,true,false,[],[(1,[0])],fun _ => 30⟩
private def reader (c : Catalog) : Reader :=
  ⟨fun _ => some c, ⟨fun _ _ => some 0,fun _ _ _ i => some (i+16),fun _ _ _ _ => some (28,0)⟩,
    ⟨fun _ _ _ => none, fun _ _ _ i => some i⟩⟩

example : Reach ((Local.mk sample catalog).machine (reader catalog)) [⟨1,10,28,0⟩] := by
  apply launch (q := request) (output := sample) (written := 30)
  · rfl
  · rfl
  · rfl
  · rfl

example : publish (reader {catalog with bodies := [(1,[0]),(2,[0,38])]})
    {request with machines := 2} sample 30 = none := rfl
example : publish (reader {catalog with slots := true}) request sample 30 = none := rfl
example : publish (reader {catalog with complete := false}) request sample 30 = none := rfl
example : publish (reader {catalog with seals := 1}) request sample 30 = none := rfl
example : publish (reader catalog) request sample 29 = none := rfl
example : scanOK 1 true false [0,0] = false := rfl
example : scanOK 2 true false [] = false := rfl

#print axioms tally_zero
#print axioms scan_iff
#print axioms parsed
#print axioms interpreted
#print axioms publication_iff
#print axioms admission
#print axioms typed_neutral
#print axioms shared
#print axioms dormant
#print axioms no_blocked_group
#print axioms launch
#print axioms all_dispatches
#print axioms saved_frames

end Omega.Synchronization.Compiler.LocalPsi
