import RuntimeJudgment
import SessionBindings

namespace Omega.Strengthening.Runtime.ScopeHistory
open ArenaGrants StoredGraph CacheScope.Session

-- Rust authenticates a live handle and its generation before reading the slot.
-- Deserialization can retain the term rows and omit every summary slot.
structure Slot where
  generation : Nat
  required : Nat

def required (read : Reader) (slots : Nat → Option Slot) (h : Key) : Option Nat := do
  let _ ← read h
  let slot ← slots h.slot
  guard (slot.generation = h.generation)
  return slot.required

private def childFits (summary : Key → Option Nat) (h : Key) (n : Nat) :=
  ∃ d, summary h = some d ∧ d ≤ n

-- These are the inequalities on each stored term in Rust's variable_bounds
-- invariant. A parent with no metadata gives no information about its children.
def rowFits (summary : Key → Option Nat) (r : TermRow Key) (d : Nat) : Prop :=
  match r with
  | .variable i => i + 1 = d
  | .constant _ | .sort _ => True
  | .pi a b | .lambda a b => childFits summary a d ∧ childFits summary b (d+1)
  | .apply a b => childFits summary a d ∧ childFits summary b d

variable {read : Reader} {ids : List Key} {v : View ids} {ds : List (DeclRow (Fin ids.length))}

theorem stored_bound (live : reindex read ids = some v)
    (stored : ∀ {h r d}, read h = some r → summary h = some d → d ≤ limit ∧ rowFits summary r d)
    (i : Fin ids.length) (hit : summary ids[i.val] = some d) :
    ∃ n, CacheScope.graphBound (v.graph ds) limit i = some n ∧ n ≤ d := by
  have hr := physical_row live i
  have ⟨fits,children⟩ := stored hr hit
  rw [CacheScope.graphBound]
  change ∃ n, CacheScope.rowBound (fun j => CacheScope.graphBound (v.graph ds) limit (widen i j))
    limit (v.row i) = some n ∧ n ≤ d
  cases row : v.row i with
  | «variable» j =>
    change rowFits summary (mapRow _ (v.row i)) d at children
    rw [row] at children
    change j + 1 = d at children
    have lt : j < limit := by omega
    simp [CacheScope.rowBound,lt,children]
  | constant | sort => exact ⟨0,rfl,Nat.zero_le _⟩
  | pi a b | lambda a b | apply a b =>
    rw [row] at children
    obtain ⟨⟨da,ha,ba⟩,⟨db,hb,bb⟩⟩ := children
    obtain ⟨ma,maRead,maSmall⟩ := stored_bound live stored (widen i a) ha
    obtain ⟨mb,mbRead,mbSmall⟩ := stored_bound live stored (widen i b) hb
    simp only [CacheScope.rowBound,maRead,mbRead]
    refine ⟨_,rfl,Nat.max_le.mpr ⟨by omega,?_⟩⟩
    apply Nat.sub_le_of_le_add
    omega
termination_by i.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

theorem closed_flag (live : reindex read ids = some v)
    (stored : ∀ {h r d}, read h = some r → required read slots h = some d →
      d ≤ limit ∧ rowFits (required read slots) r d)
    (index : rank ids h = some i) :
    (required read slots h == some 0) =
      ((required read slots h == some 0) && (CacheScope.graphBound (v.graph ds) limit i == some 0)) := by
  by_cases zero : required read slots h = some 0
  · have hit := (rank_sound index).symm ▸ zero
    obtain ⟨n,found,le⟩ := stored_bound (ds:=ds) live stored i hit
    have eq : n = 0 := by omega
    simp [zero,found,eq]
  · simp [zero]

-- Concrete entries are indexed by the scope ID minus one. Rust assigns the
-- next ID from the map's cardinality only on a new (parent, binding) edge.
abbrev Edges := List (Nat × Key)

private def extendPaths (paths : List (Option (List Key))) (edge : Nat × Key) :=
  paths ++ [do return (← paths[edge.1]?.join) ++ [edge.2]]

private def pathTable (edges : Edges) := edges.foldl extendPaths [some []]

def path (edges : Edges) (id : Nat) := (pathTable edges)[id]?.join

private theorem snoc_induction {P : List α → Prop} (xs : List α) (nil : P [])
    (append_singleton : ∀ xs x, P xs → P (xs ++ [x])) : P xs := by
  obtain ⟨ys,rfl⟩ : ∃ ys, xs = ys.reverse := ⟨xs.reverse,by simp⟩
  induction ys with
  | nil => exact nil
  | cons y ys ih => simpa using append_singleton ys.reverse y ih

private theorem pathTable_size (edges : Edges) :
    (pathTable edges).length = edges.length + 1 := by
  induction edges using snoc_induction with
  | nil => rfl
  | append_singleton edges edge ih =>
    simpa [pathTable,List.foldl_append,extendPaths] using ih

private theorem path_append (edges : Edges) (edge : Nat × Key) (id : Nat) (lt : id ≤ edges.length) :
    path (edges ++ [edge]) id = path edges id := by
  have index : id < (pathTable edges).length := by rw [pathTable_size]; omega
  simp only [path,pathTable,List.foldl_append,List.foldl_cons,List.foldl_nil,extendPaths]
  unfold pathTable at index
  rw [List.getElem?_append_left index]

private theorem path_kept (edges tail : Edges) {id : Nat} {prefixKeys : List Key}
    (old : path edges id = some prefixKeys) : path (edges ++ tail) id = some prefixKeys := by
  have fit : id ≤ edges.length := by
    apply Nat.le_of_not_gt
    intro bad
    have absent : (pathTable edges)[id]? = none := List.getElem?_eq_none (by rw [pathTable_size]; omega)
    simp [path,absent] at old
  induction tail using snoc_induction with
  | nil => simpa using old
  | append_singleton a e ih =>
    rw [← List.append_assoc,path_append _ _ _ (by simp; omega),ih]

-- The recorded suffix at a nonzero ID is its parent's suffix followed by the
-- one binding that created that ID. The (parent,key) list is physical data.
private theorem path_edge (edges : Edges) (found : edges[i]? = some (p,h))
    (prior : path edges p = some keys) (earlier : p ≤ i) :
    path edges (i+1) = some (keys ++ [h]) := by
  induction edges using snoc_induction generalizing i with
  | nil => simp at found
  | append_singleton es e ih =>
    by_cases lt : i < es.length
    · rw [List.getElem?_append_left lt] at found
      rw [path_append _ _ _ (by omega)] at prior ⊢
      exact ih found prior earlier
    · have same : i = es.length := by
        obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp found
        simp at bound
        omega
      subst i
      simp at found
      subst e
      rw [path_append _ _ _ earlier] at prior
      simp only [path,pathTable,List.foldl_append,List.foldl_cons,List.foldl_nil,extendPaths]
      change ((pathTable es ++ [do return (← (pathTable es)[p]?.join) ++ [h]])[es.length+1]?).join = _
      rw [← pathTable_size es]
      simp [path] at prior
      simp [prior]

def intern (edges : Edges) (parent : Nat) (binding : Key) : Edges × Nat :=
  let edge := (parent,binding)
  if edge ∈ edges then (edges,edges.idxOf edge + 1) else (edges ++ [edge],edges.length+1)

def walk (edges : Edges) (parent : Nat) : List Key → Edges × Nat
  | [] => (edges,parent)
  | h::hs => let (next,id) := intern edges parent h; walk next id hs

-- IDs always point to a previously allocated parent. This property starts
-- true on the empty HashMap and is preserved by every successful walk below.
def OrderedEdges (edges : Edges) :=
  ∀ (i : Nat) (edge : Nat × Key), edges[i]? = some edge → edge.1 ≤ i

private theorem path_fits (r : path edges p = some keys) : p ≤ edges.length := by
  apply Nat.le_of_not_gt
  intro bad
  have absent : (pathTable edges)[p]? = none := List.getElem?_eq_none (by rw [pathTable_size]; omega)
  simp [path,absent] at r

private theorem interned {before : Edges} (ordered : OrderedEdges before) (old : path before p = some keys) :
    let (after,id) := intern before p h
    OrderedEdges after ∧ (∃ tail, after = before ++ tail) ∧ path after id = some (keys ++ [h]) := by
  by_cases mem : (p,h) ∈ before
  · simp only [intern,mem,↓reduceIte]
    have lt := List.idxOf_lt_length_iff.mpr mem
    have found : before[before.idxOf (p,h)]? = some (p,h) := by rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
    exact ⟨ordered,⟨[],by simp⟩,path_edge before found old (ordered _ _ found)⟩
  · simp only [intern,mem,↓reduceIte]
    have fits := path_fits old
    refine ⟨?_,⟨[(p,h)],rfl⟩,?_⟩
    · intro i e found
      by_cases lt : i < before.length
      · rw [List.getElem?_append_left lt] at found
        exact ordered _ _ found
      · obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp found
        simp at bound
        have eq : i = before.length := by omega
        subst i
        simp at found
        cases found
        exact fits
    · exact path_edge _ (by simp) (path_append _ _ _ fits ▸ old) fits

theorem walked {before : Edges} (ordered : OrderedEdges before) (old : path before p = some kept) :
    let (after,id) := walk before p suffix
    OrderedEdges after ∧ (∃ tail, after = before ++ tail) ∧ path after id = some (kept ++ suffix) := by
  induction suffix generalizing before p kept with
  | nil => exact ⟨ordered,⟨[],by simp⟩,by simpa using old⟩
  | cons h hs ih =>
    cases first : intern before p h with
    | mk next id =>
      have one := interned (h:=h) ordered old
      rw [first] at one
      obtain ⟨valid,⟨mid,ext⟩,atId⟩ := one
      obtain ⟨valid',⟨endEdges,ext'⟩,atEnd⟩ := ih valid atId
      simp only [walk,first]
      exact ⟨valid',⟨mid ++ endEdges,by rw [ext',ext,List.append_assoc]⟩,by simpa using atEnd⟩

-- Read the binder types in lexical order at their physical handles. A term
-- can occur at more than one postorder index and both occurrences read alike.
private def addKey (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (ctx : Locals) (h : Key) : Option Locals := do
  let i ← rank ids h
  let A ← readTerm (v.graph ds) ids.length ctx.depth i
  return ⟨_,.ext ctx.ctx A⟩

def readKeys (v : View ids) (ds : List (DeclRow (Fin ids.length))) (keys : List Key) :=
  keys.foldlM (addKey v ds) ⟨0,.empty⟩

theorem physical_bindings (live : reindex read ids = some v)
    (hs : List (Fin ids.length)) (bound : readBindings (v.graph ds) hs = some ctx) :
    readKeys v ds (hs.map (fun i => ids[i.val])) = some ctx := by
  induction hs using snoc_induction generalizing ctx with
  | nil => exact bound
  | append_singleton hs i ih =>
    rw [read_bindings_snoc] at bound
    cases prefixCtx : readBindings (v.graph ds) hs with
    | none => simp [prefixCtx] at bound
    | some prev =>
      cases input : readTerm (v.graph ds) ids.length prev.depth i with
      | none => simp [prefixCtx,input] at bound
      | some A =>
        simp [prefixCtx,input] at bound
        subst ctx
        have inside : ids.idxOf ids[i.val] < ids.length :=
          List.idxOf_lt_length_iff.mpr (List.getElem_mem i.isLt)
        let j : Fin ids.length := ⟨_,inside⟩
        have ranked : rank ids ids[i.val] = some j := by simp [rank,handle,inside,j]
        have same := rank_sound ranked
        have phys := (physical_readback live ds i A).mpr input
        have other := (physical_readback live ds j A).mp (same ▸ phys)
        have before := ih prefixCtx
        simp only [readKeys] at before ⊢
        simp [List.foldlM_append,before,addKey,ranked,other]

def registry (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (base : List Key) (finalEdges : Edges) (id : Nat) : Option Locals := do
  readKeys v ds (base ++ (← path finalEdges id))

theorem opened {before : Edges} {id : Nat} (live : reindex read ids = some v) (valid : OrderedEdges before)
    (matched : path before p = some kept) (ran : walk before p suffix = (after,id))
    (later : finalEdges = after ++ newer) (bindings : hs.map (fun i : Fin ids.length => ids[i.val]) = base ++ (kept ++ suffix))
    (bound : readBindings (v.graph ds) hs = some ctx) :
    registry v ds base finalEdges id = some ctx := by
  have run := walked (suffix:=suffix) valid matched
  rw [ran] at run
  obtain ⟨_,_,current⟩ := run
  have finalPath := path_kept after newer current
  simp [registry,later,finalPath,← bindings,physical_bindings live hs bound]

-- Cache.rs.in preserves root and records exactly this edge equation in
-- edges_valid. A scope call returns the physical bindings after its fixed base.
-- Reconstruct that ghost suffix from the physical edges in allocation order.
theorem concrete_path (edges : Edges) (ordered : OrderedEdges edges)
    (ghost : Nat → Option (List Key)) (root : ghost 0 = some [])
    (entry : ∀ i e, edges[i]? = some e →
      ghost (i+1) = (ghost e.1).map (fun ks => ks ++ [e.2]))
    (bound : idNum ≤ edges.length) (reported : ghost idNum = some suffix) :
    path edges idNum = some suffix := by
  induction idNum using Nat.strongRecOn generalizing suffix with
  | ind n ih =>
    cases n with
    | zero =>
      rw [root] at reported
      cases reported
      simpa using path_kept [] edges (id:=0) (prefixKeys:=[]) rfl
    | succ j =>
      have small : j < edges.length := by omega
      let e := edges[j]
      have found : edges[j]? = some e := List.getElem?_eq_getElem small
      rw [entry j e found] at reported
      cases pr : ghost e.1 with
      | none => simp [pr] at reported
      | some ks =>
        simp [pr] at reported
        subst suffix
        have prior := ordered j e found
        have parent := ih e.1 (by omega) (by omega) pr
        exact path_edge edges (p:=e.1) (h:=e.2) found parent prior

theorem opened_from_scope {scope : Nat} {ghost : Nat → Option (List Key)}
    (live : reindex read ids = some v) (ordered : OrderedEdges edges)
    (root : ghost 0 = some []) (entry : ∀ i e, edges[i]? = some e →
      ghost (i+1) = (ghost e.1).map (fun ks => ks ++ [e.2]))
    (inRange : scope ≤ edges.length) (returned : ghost scope = some suffix)
    (bindings : hs.map (fun i : Fin ids.length => ids[i.val]) = base ++ suffix)
    (bound : readBindings (v.graph ds) hs = some ctx) :
    registry v ds base (edges ++ laterEdges) scope = some ctx := by
  have current := concrete_path edges ordered ghost root entry inRange returned
  have retained := path_kept edges laterEdges current
  simp [registry,retained,← bindings,physical_bindings live hs bound]

-- A receipt records its final edge snapshot once. Each scoped request
-- identifies an earlier prefix of that snapshot and its own physical binders.
theorem recorded (live : reindex read ids = some v)
    {q : Omega.DriverFlow.Handles.Request Locals Key}
    (stored : ∀ {h r d}, read h = some r → required read slots h = some d →
      d ≤ limit ∧ rowFits (required read slots) r d)
    (ranked : rank ids q.term = some i) (flag : q.closed = (required read slots q.term == some 0))
    (bound : readBindings (v.graph ds) hs = some q.context)
    (scopeCall : q.closed = false → ∃ (edges newer : Edges) (ghost : Nat → Option (List Key)) (suffix : List Key),
      finalEdges = edges ++ newer ∧ OrderedEdges edges ∧ ghost 0 = some [] ∧
      (∀ j e, edges[j]? = some e → ghost (j+1) = (ghost e.1).map (fun ks => ks ++ [e.2])) ∧
      q.localScope ≤ edges.length ∧ ghost q.localScope = some suffix ∧
      hs.map (fun j : Fin ids.length => ids[j.val]) = base ++ suffix) :
    RecordedRequest v ds limit (registry v ds base finalEdges) q := by
  refine ⟨i,ranked,?_,?_⟩
  · change q.closed = (q.closed && _)
    rw [flag]
    exact closed_flag live stored ranked
  · intro lookup
    obtain ⟨edges,newer,ghost,suffix,rfl,valid,root,entry,fit,returned,bindings⟩ := scopeCall lookup
    exact opened_from_scope live valid root entry fit returned bindings bound

#print axioms closed_flag
#print axioms opened
#print axioms opened_from_scope
#print axioms recorded
end Omega.Strengthening.Runtime.ScopeHistory
