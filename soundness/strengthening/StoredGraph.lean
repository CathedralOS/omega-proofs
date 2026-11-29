import GrantConsistency

namespace Omega.Strengthening.StoredGraph
open ArenaGrants GlobalTerms

-- A decoded term row can point only into its prefix. This rules out a cycle
-- even when it belongs to a declaration unused by either root.
structure Graph where
  size : Nat
  sourceRow : (h : Fin size) → TermRow (Fin h.val)
  declarations : List (DeclRow (Fin size))

def widen (h : Fin size) (i : Fin h.val) : Fin size := ⟨i, Nat.lt_trans i.isLt h.isLt⟩

def get (g : Graph) (h : Fin g.size) : TermRow (Fin g.size) :=
  match g.sourceRow h with
  | .variable i => .variable i
  | .sort l => .sort l
  | .constant i => .constant i
  | .pi a b => .pi (widen h a) (widen h b)
  | .lambda a b => .lambda (widen h a) (widen h b)
  | .apply a b => .apply (widen h a) (widen h b)

def handle (bound i : Nat) : Option (Fin bound) :=
  if ok : i < bound then some ⟨i,ok⟩ else none

def termRow (prior declarations : Nat) : TermRow Nat → Option (TermRow (Fin prior))
  | .variable i => some (.variable i)
  | .sort l => some (.sort l)
  | .constant i => if i < declarations then some (.constant i) else none
  | .pi a b => return .pi (← handle prior a) (← handle prior b)
  | .lambda a b => return .lambda (← handle prior a) (← handle prior b)
  | .apply a b => return .apply (← handle prior a) (← handle prior b)

def declRow (size : Nat) (d : DeclRow Nat) : Option (DeclRow (Fin size)) := do
  let ty ← handle size d.type
  match d.body with
  | none => return ⟨ty,none⟩
  | some b => return ⟨ty,some (← handle size b)⟩

def fromRows (terms : List (TermRow Nat)) (ds : List (DeclRow Nat)) : Option Graph := do
  let read (h : Fin terms.length) := termRow h.val ds.length terms[h.val]
  if ok : ∀ h, (read h).isSome then
    let rows ← ds.mapM (declRow terms.length)
    return ⟨terms.length, fun h => (read h).get (ok h), rows⟩
  else none

def readTerm (g : Graph) : (fuel n : Nat) → Fin g.size → Option (Tm n)
  | 0,_,_ => none
  | f+1,n,h => match get g h with
    | .variable i => return .var (← handle n i)
    | .sort l => some (.univ l)
    | .constant i => some (.const i)
    | .pi a b => return .pi (← readTerm g f n a) (← readTerm g f (n+1) b)
    | .lambda a b => return .lam (← readTerm g f n a) (← readTerm g f (n+1) b)
    | .apply a b => return .app (← readTerm g f n a) (← readTerm g f n b)

private theorem children_before {g : Graph} {h a b : Fin g.size}
    (row : get g h = .pi a b ∨ get g h = .lambda a b ∨ get g h = .apply a b) :
    a.val < h.val ∧ b.val < h.val := by
  cases src : g.sourceRow h <;> simp [get,src,widen] at row <;>
    obtain ⟨rfl,rfl⟩ := row <;> (rename_i a b; exact ⟨a.isLt,b.isLt⟩)

theorem read_sound {g : Graph} {n f} {h : Fin g.size} {t : Tm n}
    (ok : readTerm g f n h = some t) : Stored (get g) h t := by
  induction f generalizing n h with
  | zero => simp [readTerm] at ok
  | succ f ih =>
    cases row : get g h with
    | «variable» i =>
      by_cases scope : i < n
      · simp [readTerm,row,handle,scope] at ok
        cases ok; exact .var _ row
      · simp [readTerm,row,handle,scope] at ok
    | sort l => simp [readTerm,row] at ok; cases ok; exact .sort row
    | constant i => simp [readTerm,row] at ok; cases ok; exact .const row
    | pi a b | lambda a b | apply a b =>
      simp [readTerm,row,Option.bind_eq_some_iff] at ok
      obtain ⟨A,ha,B,hb,rfl⟩ := ok
      first | exact .pi row (ih ha) (ih hb) | exact .lam row (ih ha) (ih hb)
            | exact .app row (ih ha) (ih hb)

theorem read_complete {g : Graph} {n f} {h : Fin g.size} {t : Tm n}
    (stored : Stored (get g) h t) (room : h.val < f) : readTerm g f n h = some t := by
  induction stored generalizing f with
  | var i row => cases f <;> simp_all [readTerm,handle]
  | sort row | const row => cases f <;> simp_all [readTerm]
  | pi row _ _ ihA ihB | lam row _ _ ihA ihB | app row _ _ ihA ihB =>
    cases f with
    | zero => omega
    | succ f =>
      have earlier := children_before (by first | exact Or.inl row | exact Or.inr (Or.inl row) | exact Or.inr (Or.inr row))
      simp [readTerm,row,ihA (by omega : _ < f),ihB (by omega : _ < f)]

theorem read_exact {g : Graph} {n} {h : Fin g.size} {t : Tm n} :
    readTerm g g.size n h = some t ↔ Stored (get g) h t :=
  ⟨read_sound,fun ok => read_complete ok h.isLt⟩

def readDecl (g : Graph) (r : DeclRow (Fin g.size)) : Option Decl := do
  let ty ← readTerm g g.size 0 r.type
  match r.body with
  | none => return ⟨ty,none⟩
  | some h => return ⟨ty,some (← readTerm g g.size 0 h)⟩

def DeclStored (g : Graph) (r : DeclRow (Fin g.size)) (d : Decl) : Prop :=
  Stored (get g) r.type d.ty ∧ match r.body,d.body with
  | none,none => True
  | some h,some t => Stored (get g) h t
  | _,_ => False

theorem decl_exact {g : Graph} {r} {d} : readDecl g r = some d ↔ DeclStored g r d := by
  obtain ⟨ty,body⟩ := r
  obtain ⟨A,b⟩ := d
  cases body <;> cases b <;> simp [readDecl,DeclStored,Option.bind_eq_some_iff,← read_exact]

def rows (g : Graph) (i : Nat) := g.declarations[i]?
def signature (g : Graph) (i : Nat) := (rows g i).bind (readDecl g)
def allRead (g : Graph) : Bool := g.declarations.all fun r => (readDecl g r).isSome

theorem signature_bounded (g : Graph) : Bounded (signature g) g.declarations.length := by
  intro i d row
  by_cases high : i < g.declarations.length
  · exact high
  · simp [signature,rows,List.getElem?_eq_none (Nat.le_of_not_gt high)] at row

theorem signature_agrees {g : Graph} (ok : allRead g = true) :
    RowsAgree (get g) (rows g) (signature g) := by
  intro i
  cases hit : rows g i with
  | none => simp [signature,hit]
  | some r =>
    have mem : r ∈ g.declarations := List.mem_of_getElem? (by exact hit)
    have present := List.all_eq_true.mp ok r mem
    cases value : readDecl g r with
    | none => simp [value] at present
    | some d =>
      have stored := decl_exact.mp value
      cases hb : r.body <;> cases db : d.body <;> simp_all [signature,DeclStored]

-- A complete independently supplied signature has exactly the same declaration
-- slots, types and optional bodies as the one recovered from the row graph.
theorem signature_complete {g : Graph} {s : Sig}
    (agree : RowsAgree (get g) (rows g) s) : allRead g = true ∧ signature g = s := by
  have one (i : Nat) (r : DeclRow (Fin g.size)) (row : rows g i = some r) :
      ∃ d, s i = some d ∧ readDecl g r = some d := by
    have a := agree i
    cases val : s i with
    | none => simp [row,val] at a
    | some d =>
      refine ⟨d,rfl,decl_exact.mpr ?_⟩
      cases hb : r.body <;> cases db : d.body <;> simp_all [DeclStored]
  constructor
  · apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨i,hi,hit⟩ := List.getElem_of_mem mem
    obtain ⟨d,_,found⟩ := one i r (by simp [rows,List.getElem?_eq_getElem hi,hit])
    simp [found]
  · funext i
    cases row : rows g i with
    | none =>
      have a := agree i
      cases val : s i <;> simp_all [signature]
    | some r =>
      obtain ⟨d,val,found⟩ := one i r row
      simp [signature,row,found,val]

structure Raw where
  terms : List (TermRow Nat)
  declarations : List (DeclRow Nat)
  witness : Nat
  expected : Nat

structure Reconstructed where
  graph : Graph
  witnessHandle : Fin graph.size
  expectedHandle : Fin graph.size
  witness : Tm 0
  expected : Tm 0
  allRows : allRead graph = true
  witnessRead : readTerm graph graph.size 0 witnessHandle = some witness
  expectedRead : readTerm graph graph.size 0 expectedHandle = some expected

def reconstruct (raw : Raw) : Option Reconstructed := do
  let g ← fromRows raw.terms raw.declarations
  let w ← handle g.size raw.witness
  let e ← handle g.size raw.expected
  if ok : allRead g then
    match ht : readTerm g g.size 0 w, hT : readTerm g g.size 0 e with
    | some t, some T => return ⟨g,w,e,t,T,ok,ht,hT⟩
    | _,_ => none
  else none

-- The consumer performs the same bounded graph walk used in #105. All storage
-- and finite-signature premises come from reconstruction of this single input.
def grantsUsed (r : Reconstructed) (fuel : Nat) : Option (List Nat) := do
  let out ← walk (next (get r.graph) (rows r.graph)) fuel []
    (heapRoots [] r.witnessHandle r.expectedHandle)
  return out.val.filterMap (onlyOpaque (rows r.graph))

private theorem convertible_from_walk {r : Reconstructed} {grants : List Nat}
    (wf : GoodSig (signature r.graph))
    (checked : Checks (signature r.graph) .empty r.witness r.expected)
    (formed : Checks (signature r.graph) .empty r.expected (.univ sortLevel))
    (goal : Conv (signature r.graph) r.expected (ordinaryBottom level)) (done : grantsUsed r fuel = some found)
    (policy : found.all grants.contains = true) :
    ∃ i d, Needed (signature r.graph) .empty r.witness r.expected i ∧
      signature r.graph i = some d ∧ d.body = none ∧ i ∈ found ∧ i ∈ grants := by
  unfold grantsUsed at done
  obtain ⟨out,_,outEq⟩ := Option.bind_eq_some_iff.mp done
  cases outEq
  exact completed_convertible_needs_grant (signature_bounded _) wf checked formed goal
    (signature_agrees r.allRows) (read_exact.mp r.witnessRead) (read_exact.mp r.expectedRead)
    out.property policy

def eraseTerm : TermRow (Fin n) → TermRow Nat
  | .variable i => .variable i
  | .sort l => .sort l
  | .constant i => .constant i
  | .pi a b => .pi a.val b.val
  | .lambda a b => .lambda a.val b.val
  | .apply a b => .apply a.val b.val

def eraseDecl (r : DeclRow (Fin n)) : DeclRow Nat := ⟨r.type.val,r.body.map Fin.val⟩

private theorem handle_val {n i} {h : Fin n} (hit : handle n i = some h) : h.val = i := by
  unfold handle at hit; split at hit <;> cases hit; rfl

private theorem termRow_val {raw : TermRow Nat} {r : TermRow (Fin n)}
    (ok : termRow n count raw = some r) : eraseTerm r = raw := by
  cases raw with
  | «variable» | sort => cases ok; rfl
  | constant i => by_cases hi : i < count <;> simp_all [termRow]; cases ok; rfl
  | pi | lambda | apply =>
    simp [termRow,Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,rfl⟩ := ok
    simp [eraseTerm,handle_val ha,handle_val hb]

private theorem declRow_val {raw : DeclRow Nat} {r : DeclRow (Fin n)}
    (ok : declRow n raw = some r) : eraseDecl r = raw := by
  obtain ⟨ty,b⟩ := raw
  cases b <;> simp [declRow,Option.bind_eq_some_iff] at ok
  · obtain ⟨a,ha,rfl⟩ := ok; simp [eraseDecl,handle_val ha]
  · obtain ⟨a,ha,b,hb,rfl⟩ := ok; simp [eraseDecl,handle_val ha,handle_val hb]

private theorem mapped_rows {ds : List (DeclRow Nat)} {out : List (DeclRow (Fin n))}
    (ok : ds.mapM (declRow n) = some out) : out.map eraseDecl = ds := by
  induction ds generalizing out with
  | nil => cases ok; rfl
  | cons d ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨row,hr,tail,ht,rfl⟩ := ok
    simp [declRow_val hr,ih ht]

theorem graph_source {g : Graph} (ok : fromRows terms ds = some g) :
    List.ofFn (fun h => eraseTerm (g.sourceRow h)) = terms ∧ g.declarations.map eraseDecl = ds := by
  unfold fromRows at ok
  dsimp only at ok
  split at ok
  next allOK =>
    obtain ⟨rows,hr,equal⟩ := Option.bind_eq_some_iff.mp ok
    cases equal
    refine ⟨?_,mapped_rows hr⟩
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_ofFn]
      apply termRow_val
      exact (Option.some_get (allOK ⟨i,h₂⟩)).symm
  next => contradiction

theorem reconstruct_source {raw : Raw} {r : Reconstructed} (decoded : reconstruct raw = some r) :
    List.ofFn (fun h => eraseTerm (r.graph.sourceRow h)) = raw.terms ∧
    r.graph.declarations.map eraseDecl = raw.declarations ∧
    r.witnessHandle.val = raw.witness ∧ r.expectedHandle.val = raw.expected := by
  unfold reconstruct at decoded
  obtain ⟨g,hg,afterGraph⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨w,hw,afterWitness⟩ := Option.bind_eq_some_iff.mp afterGraph
  obtain ⟨e,he,afterExpected⟩ := Option.bind_eq_some_iff.mp afterWitness
  split at afterExpected
  · split at afterExpected <;> cases afterExpected
    exact ⟨(graph_source hg).1,(graph_source hg).2,handle_val hw,handle_val he⟩
  · contradiction

def authorized (raw : Raw) (fuel : Nat) (grants : List Nat) : Option (Reconstructed × List Nat) := do
  let r ← reconstruct raw
  let found ← grantsUsed r fuel
  if found.all grants.contains then some (r,found) else none

theorem authorized_parts {r : Reconstructed} (ok : authorized raw fuel grants = some (r,found)) :
    reconstruct raw = some r ∧ grantsUsed r fuel = some found ∧ found.all grants.contains = true := by
  unfold authorized at ok
  obtain ⟨result,decoded,middle⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨reported,done,finalEq⟩ := Option.bind_eq_some_iff.mp middle
  split at finalEq
  next allowed => cases finalEq; exact ⟨decoded,done,allowed⟩
  next => contradiction

theorem original_opaque {r : Reconstructed} (decoded : reconstruct raw = some r)
    (row : signature r.graph i = some d) (bodyless : d.body = none) :
    ∃ physical, raw.declarations[i]? = some physical ∧ physical.body = none := by
  have same := signature_agrees r.allRows i
  cases stored : rows r.graph i with
  | none => simp [stored,row] at same
  | some p =>
    cases body : p.body with
    | some b => simp [stored,row,body,bodyless] at same
    | none =>
      refine ⟨eraseDecl p,?_,by simp [eraseDecl,body]⟩
      rw [← (reconstruct_source decoded).2.1,List.getElem?_map]
      change Option.map eraseDecl (rows r.graph i) = some (eraseDecl p)
      simp [stored]

-- A successful read and policy check supplies the same ordinal in the raw
-- declaration array, the completed walk, and the caller's grants.
theorem reconstructed_convertible_needs_grant {raw : Raw} {r : Reconstructed} {grants found : List Nat}
    (ok : authorized raw fuel grants = some (r,found)) (wf : GoodSig (signature r.graph))
    (checked : Checks (signature r.graph) .empty r.witness r.expected)
    (formed : Checks (signature r.graph) .empty r.expected (.univ sortLevel))
    (goal : Conv (signature r.graph) r.expected (ordinaryBottom level)) :
    ∃ i d physical, Needed (signature r.graph) .empty r.witness r.expected i ∧
      signature r.graph i = some d ∧ d.body = none ∧
      raw.declarations[i]? = some physical ∧ physical.body = none ∧ i ∈ found ∧ i ∈ grants := by
  obtain ⟨decoded,done,policy⟩ := authorized_parts ok
  obtain ⟨i,d,needed,row,bodyless,used,permitted⟩ := convertible_from_walk wf checked formed goal done policy
  obtain ⟨physical,original,empty⟩ := original_opaque decoded row bodyless
  exact ⟨i,d,physical,needed,row,bodyless,original,empty,used,permitted⟩

theorem reconstructed_bottom_needs_grant {raw : Raw} {r : Reconstructed} {grants found : List Nat}
    (ok : authorized raw fuel grants = some (r,found)) (wf : GoodSig (signature r.graph))
    (checked : Checks (signature r.graph) .empty r.witness r.expected)
    (goal : r.expected = ordinaryBottom level) :
    ∃ i d physical, Needed (signature r.graph) .empty r.witness r.expected i ∧
      signature r.graph i = some d ∧ d.body = none ∧
      raw.declarations[i]? = some physical ∧ physical.body = none ∧ i ∈ found ∧ i ∈ grants := by
  apply reconstructed_convertible_needs_grant ok wf checked (sortLevel := max (level+1) level) (level := level)
  · rw [goal]
    exact ⟨_,.pi .sort .refl (.var 0) .refl,_,.refl,.refl⟩
  · rw [goal]; exact ⟨_,.refl,.refl⟩

#print axioms reconstructed_convertible_needs_grant
#print axioms read_exact
#print axioms decl_exact
#print axioms signature_complete
#print axioms reconstruct_source
#print axioms reconstructed_bottom_needs_grant

-- Reading a represented closed witness and goal always succeeds on a valid
-- input table, including every independently represented declaration.
theorem reconstruct_complete {raw : Raw} {g : Graph} {w e : Fin g.size} {t T : Tm 0} {s : Sig}
    (table : fromRows raw.terms raw.declarations = some g)
    (hw : handle g.size raw.witness = some w) (he : handle g.size raw.expected = some e)
    (agree : RowsAgree (get g) (rows g) s)
    (witness : Stored (n := 0) (get g) w t) (expected : Stored (n := 0) (get g) e T) :
    ∃ r, reconstruct raw = some r ∧ r.witness = t ∧ r.expected = T := by
  have allOk := (signature_complete agree).1
  have ht := read_exact.mpr witness
  have hT := read_exact.mpr expected
  unfold reconstruct
  simp [table,hw,he,allOk]
  split
  · rename_i t' T' ht' hT'
    rw [ht] at ht'; rw [hT] at hT'
    cases ht'; cases hT'; exact ⟨_,rfl,rfl,rfl⟩
  · rename_i absent
    exact False.elim (absent t T ht hT)

#print axioms reconstruct_complete

namespace Examples

-- Declaration 0 is an axiom. Declaration 1 defines an alias using it. The
-- public report follows the alias body to the one opaque ordinal.
private def alias : Raw :=
  ⟨[.sort 0,.variable 0,.pi 0 1,.constant 0,.constant 1],
    [⟨2,none⟩,⟨2,some 3⟩],4,2⟩

theorem rejects_unrelated_ordinal : (authorized alias 48 [1]).isNone := by decide
theorem accepts_used_ordinal : (authorized alias 48 [0]).isSome := by decide
theorem alias_grants : (reconstruct alias).bind (grantsUsed · 48) = some [0] := by decide

-- Row 1 is a free index at the root, then bound at two different depths.
private def shared : Raw :=
  ⟨[.sort 0,.variable 0,.pi 0 1,.lambda 0 2,.apply 3 2],[],4,2⟩

private def sharedShape : Bool := Id.run do
  let some r := reconstruct shared | return false
  match r.witness with
  | .app (.lam (.univ 0) (.pi (.univ 0) (.var a))) (.pi (.univ 0) (.var b)) =>
      return a.val == 0 && b.val == 0
  | _ => return false

theorem shared_under_binders : sharedShape = true := by decide
theorem free_variable_rejected : (reconstruct {shared with witness := 1}).isNone := by decide
theorem same_row_wrong_scope : (reconstruct {shared with terms := shared.terms ++ [.pi 1 1], witness := 5}).isNone := by decide
theorem dangling_constant : (reconstruct {alias with declarations := [⟨2,none⟩]}).isNone := by decide
theorem missing_body : (reconstruct {alias with declarations := [⟨2,none⟩,⟨2,some 50⟩]}).isNone := by decide
theorem missing_root : (reconstruct {alias with expected := 5}).isNone := by decide
theorem forward_child : (reconstruct {alias with terms := .pi 0 1 :: alias.terms}).isNone := by decide
theorem unused_bad_type : (reconstruct {alias with declarations := alias.declarations ++ [⟨1,none⟩]}).isNone := by decide

-- The expected handle points to declaration 2. Its checked definition
-- discards its argument during beta reduction, but the stored argument
-- still makes opaque declaration 1 reachable. The witness uses ordinal 0.
private def aliasGoal : Raw :=
  ⟨[.sort 0,.variable 0,.pi 0 1,.constant 0,.constant 1,.lambda 2 2,
    .apply 5 4,.sort 1,.constant 2],[⟨2,none⟩,⟨2,none⟩,⟨7,some 6⟩],3,8⟩
private def aliasResult := (reconstruct aliasGoal).get (by decide)

theorem original_goal_converts : Conv (signature aliasResult.graph) aliasResult.expected (ordinaryBottom 0) := by
  have lookup : signature aliasResult.graph 2 =
      some ⟨.univ 1,some (.app (.lam (ordinaryBottom 0) (.pi (.univ 0) (.var 0))) (.const 1))⟩ := by rfl
  change Conv (signature aliasResult.graph) (.const 2) (ordinaryBottom 0)
  exact ⟨_,.cons (.delta lookup rfl) (.cons .beta .refl),.refl⟩

theorem original_goal_keeps_discarded_argument :
    (authorized aliasGoal 64 [0,1]).isSome ∧ (authorized aliasGoal 64 [0]).isNone ∧
    (authorized {aliasGoal with expected := 2} 64 [0]).isSome := by decide

end Examples

end Omega.Strengthening.StoredGraph
