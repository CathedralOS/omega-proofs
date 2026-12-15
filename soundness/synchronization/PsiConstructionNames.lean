import PsiEntryNames
import PsiServiceWire
import PsiSourceDigest

namespace Omega.Synchronization.Compiler.Construction
open ExitWire

-- A label alone cannot identify a local nested state or a provider. Keep
-- the complete declaration path, including any specialization suffix.
structure WaitName where
  id : Nat
  localOwner : Bool
  path : String
  deriving DecidableEq, Repr

structure NameFrame where
  scope : ServiceScope
  spans : Identities
  directory : EntryNames.Names
  console : ServiceWire.Reading

private def hex (key : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  key.data.foldl (fun s b =>
    (s.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!) ""

-- Check the declaration-to-machine bijection before classifying flags.
-- Boundary rows have separate service identities and are never workers.
def NameFrame.Layout (f : NameFrame) : Prop :=
  let n := f.directory.names.length
  let roles := ServiceWire.Profile.console.roles.length
  let machines := (List.range' 1 n).map fun id => (id,1,id)
  let boundaries := (List.range' 1 roles).map fun id => (n+id,2,id)
  f.directory.entry = 1 ∧ f.console.entry = 1 ∧
  f.scope.rows.size = n + roles ∧ f.scope.plan.callables = boundaries ++ machines ∧
  (f.scope.rows[0]?.bind fun row => row.2.package) = some f.console.entryOwner ∧
  f.console.entryOwner.size = 32 ∧ hex f.console.entryOwner ≠ ServiceWire.consoleKey ∧
  f.console.flags = (f.scope.rows.toList.take n).map (fun row => row.1.mayBlock)

instance (f) : Decidable (NameFrame.Layout f) := by unfold NameFrame.Layout; infer_instance

def NameFrame.marked (f : NameFrame) : List Nat :=
  (List.range' 1 f.directory.names.length).filter fun id =>
    (f.scope.rows[id-1]?.map fun row => row.1.mayBlock).getD false

def WaitName.owner (w : WaitName) (f : NameFrame) :=
  if w.localOwner then hex f.console.entryOwner else ServiceWire.consoleKey

def identityAt (bytes : ByteArray) (f : NameFrame) (index : Nat) : Option String := do
  let (pos,len) ← f.spans[index]?
  guard (len > 0 ∧ pos + len ≤ bytes.size)
  String.fromUTF8? (bytes.extract pos (pos+len))

private def nominalStart (key : String) := "nominal(package-owner(32:" ++ key ++ "),path("

def nominal (key path : String) := nominalStart key ++ path ++ "))"

def semantic (key path callable : String) :=
  "package:" ++ key ++ "::declaration(path(" ++ path ++ ")," ++ callable ++ ")"

def rawName? (bytes : ByteArray) (f : NameFrame) (id : Nat) : Option WaitName := do
  let (d,h) ← f.scope.rows[id-1]?
  let key ← h.package
  let text ← identityAt bytes f d.fields.machine
  let rest ← text.dropPrefix? (nominalStart (hex key))
  let path ← rest.toString.dropSuffix? "))"
  return ⟨id, key == f.console.entryOwner, path.toString⟩

private def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_') && rest.all (fun x => x.isAlphanum || x == '_')

-- Same escaping as framed_atom in type_identity/encoding.rs.
private def escape (s : String) : String :=
  s.foldl (fun out c =>
    if ['\\','(',')',','].contains c then (out.push '\\').push c else out.push c) ""

-- A nested declaration names the parent through the domain-separated
-- content digest of the complete parent callable. Use the same input
-- framing as machine_callable_identity_parts and DomainDigestEncoder.
private def nested (file parent child callable : String) : String :=
  let text := callable.toUTF8
  let length := (List.range 8).foldl
    (fun b i => b.push (text.size >>> (8*i)).toUInt8)
    ("omega.nested-machine-owner.v1".toUTF8.push 0)
  let key := hex (SourceDigest.digest (length ++ text))
  file ++ "::nested-machine(owner(" ++ parent ++ "#" ++ key ++ "),name(" ++ child ++ "))"

-- Parameters remain part of the complete callable and semantic equality.
-- Only its name and framing are interpreted here. Parameter typing is
-- checked separately by the compiler.
private def callableMatches (key path fn : String) : Bool := Id.run do
  let start := "named-callable(path(" ++ escape (nominal key (escape path)) ++ "),parameters("
  let some rest := fn.dropPrefix? start | return false
  let some args := rest.toString.dropSuffix? "),result-dispatch())" | return false
  let mut escaped := false
  for c in args.toString.toList do
    if escaped then
      if !['\\','(',')',','].contains c then return false
      escaped := false
    else if c == '\\' then escaped := true
    else if ['(',')',',','\x00'].contains c then return false
  return !escaped

-- scopeDeclaration accepts only a 49-byte specialization with no capture.
-- Its four independent indices name the unspecialized template.
private def template? (bytes : ByteArray) (f : NameFrame) (d : ScopeDecl) :
    Option (String × String × String × String) := do
  guard (d.specialized ∧ d.encoded.size ≥ 49)
  let indices : Read (Nat × Nat × Nat × Nat) := do
    return (← word32, ← word32, ← word32, ← word32)
  let size := d.encoded.size
  let .ok ((m,s,c,t),_) := indices.run ⟨d.encoded,size-49,size,f.spans.size⟩ | none
  return (← identityAt bytes f m, ← identityAt bytes f s, ← identityAt bytes f c, ← identityAt bytes f t)

private def spelling? (bytes : ByteArray) (f : NameFrame) (ws : List WaitName)
    (w : WaitName) (d : ScopeDecl) (fn : String) : Option Unit := do
  let key := w.owner f
  let file :: machine :: rest := w.path.splitOn "::" | none
  let stem ← file.dropSuffix? ".omg"
  guard (identifier stem.toString)
  let base ← if d.specialized then do
    let [name,n] := machine.splitOn "$specialized$value$" | none
    let number ← n.toNat?
    guard (toString number = n)
    pure name
  else pure machine
  guard (identifier base)
  let mut state := "entry"
  let mut label := base
  let mut target := w.path
  let mut template := file ++ "::" ++ base
  let mut templateTarget := template
  match rest with
  | [] => pure ()
  | [child] =>
    guard (identifier child)
    template := template ++ "::" ++ child
    if base.toList.head?.any Char.isUpper then
      guard (!d.specialized)
      label := base ++ "::" ++ child
      state := child
    else
      label := child
      let parent ← ws.find? fun p => p.localOwner == w.localOwner && p.path == file ++ "::" ++ machine
      let (pd,ph) ← f.scope.rows[parent.id-1]?
      target := nested file machine child ph.evaluation
      if d.specialized then
        let (_,_,parentFn,_) ← template? bytes f pd
        templateTarget := nested file base child parentFn
  | _ => none
  guard (f.directory.names.lookup w.id = some label)
  guard (identityAt bytes f d.fields.state = some (nominal key (w.path ++ "::" ++ state)))
  guard (callableMatches key target fn)
  if d.specialized then
    let (m,s,c,t) ← template? bytes f d
    guard (m = nominal key template ∧ s = nominal key (template ++ "::entry"))
    guard (callableMatches key templateTarget c ∧ t = semantic key template c)
  return ()

def MatchesMachine (bytes : ByteArray) (f : NameFrame) (ws : List WaitName)
    (w : WaitName) (flag : Bool) (d : ScopeDecl) (h : ScopeHeader) : Prop :=
  let key := w.owner f
  d.mayBlock = flag ∧ h.eligible = true ∧ h.supplied = true ∧
  (if w.localOwner then h.package = some f.console.entryOwner
    else h.package.map hex = some ServiceWire.consoleKey) ∧
  identityAt bytes f d.fields.machine = some (nominal key w.path) ∧
  identityAt bytes f d.fields.callable = some h.evaluation ∧
  identityAt bytes f d.fields.semantic = some (semantic key w.path h.evaluation) ∧
  spelling? bytes f ws w d h.evaluation = some ()

instance (b f ws w flag d h) : Decidable (MatchesMachine b f ws w flag d h) := by
  unfold MatchesMachine; infer_instance

abbrev MatchesWait (b : ByteArray) (f : NameFrame) (ws : List WaitName) (w : WaitName) :=
  MatchesMachine b f ws w true

def matchesRow (b : ByteArray) (f : NameFrame) (ws : List WaitName) (w : WaitName) : Bool :=
  match f.scope.rows[w.id-1]? with
  | none => false
  | some (d,h) => decide (MatchesWait b f ws w d h)

def CheckedNames (b : ByteArray) (f : NameFrame) (ws : List WaitName) : Prop :=
  ws.map WaitName.id = f.marked ∧ (ws.map fun w => (w.localOwner,w.path)).Nodup ∧
  ws.all (matchesRow b f ws) = true

instance (b f ws) : Decidable (CheckedNames b f ws) := by unfold CheckedNames; infer_instance

def audit? (bytes : ByteArray) : Option (NameFrame × List WaitName) := do
  let .ok ((1,scope,spans),_) := serviceEnvelope.run ⟨bytes,0,bytes.size,0⟩ | none
  let directory ← EntryNames.decode? bytes
  let console ← ServiceWire.decode? .console bytes
  let f : NameFrame := ⟨scope,spans,directory,console⟩
  guard f.Layout
  let ws ← f.marked.mapM (rawName? bytes f)
  guard (CheckedNames bytes f ws)
  return (f,ws)

def names? (bytes : ByteArray) := (audit? bytes).map Prod.snd

def NameFrame.ReadFrom (f : NameFrame) (b : ByteArray) : Prop :=
  (∃ stop, serviceEnvelope.run ⟨b,0,b.size,0⟩ = .ok ((1,f.scope,f.spans),stop)) ∧
  EntryNames.decode? b = some f.directory ∧
  ServiceWire.decode? .console b = some f.console ∧ f.Layout

variable {b : ByteArray} {ws : List WaitName} {f : NameFrame} {w v : WaitName}

theorem audit_exact (h : audit? b = some (f,ws)) :
    f.ReadFrom b ∧ CheckedNames b f ws := by
  unfold audit? at h
  split at h
  next scope spans stop read =>
    obtain ⟨directory,dir,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨console,service,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,layout,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,checked,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨⟨stop,read⟩,dir,service,by simpa [guard,failure] using layout⟩,
      by simpa [guard,failure] using checked⟩
  · contradiction

theorem names_exact (h : names? b = some ws) :
    ∃ f : NameFrame, f.ReadFrom b ∧ CheckedNames b f ws := by
  obtain ⟨⟨frame,rows⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨frame,audit_exact ok⟩

-- Every and only marked machine appears. A blocking boundary declaration
-- cannot extend this list even when it has the same human-readable label.
theorem marked_exact (ok : CheckedNames b f ws) (id : Nat) :
    (∃ w ∈ ws, w.id = id) ↔ 1 ≤ id ∧ id ≤ f.directory.names.length ∧
      ∃ d h, f.scope.rows[id-1]? = some (d,h) ∧ d.mayBlock = true := by
  rw [← List.mem_map (f := WaitName.id), ok.1, NameFrame.marked, List.mem_filter, List.mem_range'_1]
  cases row : f.scope.rows[id-1]? with
  | none => simp
  | some pair =>
    obtain ⟨d,h⟩ := pair
    simp [and_assoc]
    omega

private theorem matched {reported : List WaitName} (ok : matchesRow b f reported w = true) :
    ∃ d h, f.scope.rows[w.id-1]? = some (d,h) ∧ MatchesWait b f reported w d h := by
  unfold matchesRow at ok
  split at ok
  · contradiction
  next d h row => exact ⟨d,h,row,of_decide_eq_true ok⟩

theorem name_site (ok : CheckedNames b f ws) (mem : w ∈ ws) :
    ∃ d h, f.scope.rows[w.id-1]? = some (d,h) ∧ MatchesWait b f ws w d h :=
  matched (List.all_eq_true.mp ok.2.2 w mem)

-- A fixed row determines its owner and its full path. This only cancels
-- equal strings and uses distinct owner keys, with no digest injectivity.
theorem name_unique (read : f.ReadFrom b) (ok : CheckedNames b f ws)
    (mem : w ∈ ws) (same : v.id = w.id) {reported : List WaitName}
    (accept : matchesRow b f reported v = true) : v = w := by
  obtain ⟨d,h,row,valid⟩ := name_site ok mem
  obtain ⟨d',h',row',valid'⟩ := matched accept
  rw [same,row] at row'
  cases Option.some.inj row'
  obtain ⟨_,_,_,owner,nom,_⟩ := valid
  obtain ⟨_,_,_,other,nom',_⟩ := valid'
  obtain ⟨_,_,_,_,_,_,different,_⟩ := read.2.2.2
  have equal : v.localOwner = w.localOwner := by
    cases i : v.localOwner <;> cases j : w.localOwner <;> simp [i,j] at owner other ⊢
    · rw [owner] at other
      exact different (by simpa using other)
    · rw [other] at owner
      exact different (by simpa using owner)
  have path : v.path = w.path := by
    have agree := Option.some.inj (nom'.symm.trans nom)
    simpa only [nominal,WaitName.owner,equal,String.append_left_inj,String.append_right_inj] using agree
  cases w; cases v; rw [WaitName.mk.injEq]; exact ⟨same,equal,path⟩

-- Swapping the numeric ID while keeping a name and owner intact fails
-- even if the other reported names also change.
theorem swapped_id (read : f.ReadFrom b) (ok : CheckedNames b f ws)
    (left : w ∈ ws) (right : v ∈ ws) (diff : w.id ≠ v.id) (reported : List WaitName) :
    matchesRow b f reported {w with id := v.id} = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have same := name_unique (v := {w with id := v.id}) read ok right rfl accepted
  let key := fun a : WaitName => (a.localOwner,a.path)
  have eq := congrArg key same
  change key w = key v at eq
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp left
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp right
  have hi' : i < (ws.map key).length := by simpa
  have hj' : j < (ws.map key).length := by simpa
  have matchAt : (ws.map key)[i] = (ws.map key)[j] := by simpa only [List.getElem_map] using eq
  have ij := ok.2.1.getElem_inj.mp matchAt
  subst j
  exact diff rfl

#print axioms audit_exact
#print axioms names_exact
#print axioms marked_exact
#print axioms name_site
#print axioms name_unique
#print axioms swapped_id

end Omega.Synchronization.Compiler.Construction
