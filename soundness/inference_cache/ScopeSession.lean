import ScopeHistory
import Compiled

namespace Omega.Strengthening.Runtime.ScopeSession
open ArenaGrants CacheScope.Session ScopeHistory Omega.DriverScope

structure Lookup where
  edges : Edges
  active : List (Key × Nat)
  number : Nat

-- The loop starts from the last matched ID. Record each remaining binding
-- alongside the number returned by its actual (parent, handle) insertion.
def grow (edges : Edges) (p : Nat) : List Key → Lookup
  | [] => ⟨edges,[],p⟩
  | h::hs =>
    let (next,i) := intern edges p h
    let r := grow next i hs
    ⟨r.edges,(h,i)::r.active,r.number⟩

theorem grow_walk (edges : Edges) (p : Nat) (hs : List Key) :
    ((grow edges p hs).edges,(grow edges p hs).number) = walk edges p hs := by
  induction hs generalizing edges p with
  | nil => rfl
  | cons h hs ih =>
    cases ins : intern edges p h with
    | mk e i => simpa [grow,ScopeHistory.walk,ins] using ih e i

-- Rust compares the whole generational handle, retains the longest equal
-- prefix, and truncates the previously active vector at its first mismatch.
def lookup (edges : Edges) (p : Nat) : List (Key × Nat) → List Key → Lookup
  | (old,i)::prior, h::hs =>
    if old = h then
      let r := lookup edges i prior hs
      ⟨r.edges,(old,i)::r.active,r.number⟩
    else grow edges p (h::hs)
  | _, hs => grow edges p hs

def Chain (e : Edges) (kept : List Key) : List (Key × Nat) → Prop
  | [] => True
  | (h,i)::rest => path e i = some (kept ++ [h]) ∧ Chain e (kept ++ [h]) rest

private theorem grow_chain (ordered : OrderedEdges e) (current : path e p = some kept) (hs : List Key) :
    Chain (grow e p hs).edges kept (grow e p hs).active := by
  induction hs generalizing e p kept with
  | nil => trivial
  | cons h hs ih =>
    cases ins : intern e p h with
    | mk next i =>
      have one := walked (suffix:=[h]) ordered current
      simp only [ScopeHistory.walk,ins] at one
      obtain ⟨valid,_,prefixPath⟩ := one
      have many := walked (suffix:=hs) valid prefixPath
      rw [← grow_walk] at many
      obtain ⟨_,⟨tail,last⟩,_⟩ := many
      simp only [grow,ins,Chain]
      exact ⟨last ▸ path_kept next tail prefixPath,ih valid prefixPath⟩

private def ValidLookup (e : Edges) (kept hs : List Key) (r : Lookup) : Prop :=
  OrderedEdges r.edges ∧ (∃ tail, r.edges = e ++ tail) ∧ path r.edges r.number = some (kept ++ hs)
  ∧ Chain r.edges kept r.active

private theorem growth (ordered : OrderedEdges e) (current : path e p = some kept) (hs : List Key) :
    ValidLookup e kept hs (grow e p hs) := by
  have many := walked (suffix:=hs) ordered current
  rw [← grow_walk] at many
  exact ⟨many.1,many.2.1,many.2.2,grow_chain ordered current hs⟩

private theorem looked (ordered : OrderedEdges e) (current : path e p = some kept) (prior : Chain e kept active) :
    ValidLookup e kept hs (lookup e p active hs) := by
  induction active generalizing p kept hs with
  | nil => exact growth ordered current hs
  | cons edge rest ih =>
    obtain ⟨k,i⟩ := edge
    cases hs with
    | nil => exact growth ordered current []
    | cons h hs =>
      by_cases matchKey : k = h
      · subst k
        obtain ⟨valid,⟨newEdges,ext⟩,out,suffix⟩ := ih prior.1 prior.2 (hs:=hs)
        simp only [lookup,↓reduceIte,ValidLookup,Chain]
        exact ⟨valid,⟨newEdges,ext⟩,by simpa using out,ext ▸ path_kept e newEdges prior.1,suffix⟩
      · simpa [lookup,matchKey] using growth ordered current (h::hs)

structure State where
  bindings : List Key
  frames : List (Slot Key)
  edges : Edges
  active : List (Key × Nat)

structure Event where
  bindings : List Key
  scope : Nat
  deriving DecidableEq

def initial (base : List Key) : State := ⟨base,[],[],[]⟩

-- InferredTypes::under saves the initial length. Only the active bindings
-- following that fixed prefix enter the interner on a scoped cache request.
def observe (base : List Key) (s : State) : Lookup :=
  lookup s.edges 0 s.active (s.bindings.drop base.length)

-- Rust's map assigns a positive scope ID to each (parent ID, binding).
-- Number the snapshot's rows from one, as the map does.
abbrev Entries := (Nat × Key) → Option Nat

def activeParent (p : Nat) : List (Key × Nat) → Nat
  | [] => p
  | (_,i)::rest => activeParent i rest

def activeKeys (p : Nat) : List (Key × Nat) → Edges
  | [] => []
  | (h,i)::rest => (p,h)::activeKeys i rest

def ActiveEdges (entries : Entries) (p : Nat) : List (Key × Nat) → Prop
  | [] => True
  | (h,i)::rest => entries (p,h) = some i ∧ ActiveEdges entries i rest

structure PhysicalReturn (before : Edges) (bindings : List Key) (r : Lookup) where
  entries : Entries
  ordered : OrderedEdges r.edges
  indexed : ∀ {i key}, r.edges[i]? = some key → entries key = some (i+1)
  inverse : ∀ {key id}, entries key = some id → ∃ i, id = i+1 ∧ r.edges[i]? = some key
  retained : r.edges.take before.length = before
  appended : ∀ key ∈ r.edges.drop before.length, key ∈ activeKeys 0 r.active
  links : ActiveEdges entries 0 r.active
  bindingsMatch : r.active.map Prod.fst = bindings
  lastId : activeParent 0 r.active = r.number

private theorem physical_edge {before : Edges} {id : Nat} (ret : PhysicalReturn before bs r)
    (prior : path r.edges p = some kept) (entry : ret.entries (p,h) = some id) :
    path r.edges id = some (kept ++ [h]) := by
  obtain ⟨j,rfl,row⟩ := ret.inverse entry
  exact path_edge r.edges row prior (ret.ordered j _ row)

private theorem active_paths {before : Edges} (ret : PhysicalReturn before bs r)
    (prior : path r.edges p = some kept) (links : ActiveEdges ret.entries p live) :
    Chain r.edges kept live ∧ path r.edges (activeParent p live) = some (kept ++ live.map Prod.fst) := by
  induction live generalizing p kept with
  | nil => exact ⟨trivial,by simpa [activeParent] using prior⟩
  | cons a rest ih =>
    obtain ⟨h,i⟩ := a
    have next := physical_edge ret prior links.1
    obtain ⟨chain,finish⟩ := ih next links.2
    exact ⟨⟨next,chain⟩,by simpa [activeParent] using finish⟩

private theorem physical_lookup {before : Edges} (ret : PhysicalReturn before bs r) :
    ValidLookup before [] bs r := by
  have root : path r.edges 0 = some [] := by
    simpa using path_kept [] r.edges (id:=0) (prefixKeys:=[]) rfl
  obtain ⟨chain,finish⟩ := active_paths ret root ret.links
  refine ⟨ret.ordered,⟨r.edges.drop before.length,?_⟩,?_,chain⟩
  · exact (List.take_append_drop before.length r.edges).symm.trans
      (congrArg (· ++ r.edges.drop before.length) ret.retained)
  · simpa [ret.lastId,ret.bindingsMatch] using finish

inductive Run (base : List Key) : State → List Event → Prop where
  | start : Run base (initial base) []
  | driver : Run base s events →
      DriverScope.Step Compiled.program (s.bindings,s.frames) (bindings,frames) →
      Run base {s with bindings,frames} events
  | scopedCall : Run base s events →
      Run base {s with edges := (observe base s).edges,active := (observe base s).active}
        (⟨s.bindings,(observe base s).number⟩::events)

  | physicalCall : Run base s events →
      PhysicalReturn s.edges (s.bindings.drop base.length) r →
      Run base {s with edges := r.edges,active := r.active} (⟨s.bindings,r.number⟩::events)

private theorem fit_prefix {frames : List (Slot Key)} (fit : Fits base bindings frames) :
    Prefix base bindings := by
  induction frames generalizing bindings with
  | nil => exact ⟨[],by simpa [Fits] using fit⟩
  | cons f fs ih =>
    cases f with
    | plain => exact ih fit
    | guarded => exact ih fit.2
    | saved snapshot =>
      obtain ⟨left,lo⟩ := ih fit.2
      obtain ⟨right,hi⟩ := fit.1
      exact ⟨left ++ right,by simp [hi,lo,List.append_assoc]⟩

private structure Valid (base : List Key) (s : State) (events : List Event) : Prop where
  fit : Fits base s.bindings s.frames
  ordered : OrderedEdges s.edges
  active : Chain s.edges [] s.active
  calls : ∀ ev ∈ events, ∃ suffix, ev.bindings = base ++ suffix ∧ path s.edges ev.scope = some suffix

private theorem root_path (e : Edges) : path e 0 = some [] := by
  simpa using path_kept [] e (id:=0) (prefixKeys:=[]) rfl

theorem root_lookup (ordered : OrderedEdges edges) (chain : Chain edges [] active) (xs : List Key) :
    let r := lookup edges 0 active xs
    OrderedEdges r.edges ∧ (∃ tail, r.edges = edges ++ tail) ∧
      path r.edges r.number = some xs ∧ Chain r.edges [] r.active := by
  simpa [ValidLookup] using looked (hs:=xs) ordered (root_path edges) chain

private theorem Valid.withReturn (ih : Valid base s events)
    (visit : ValidLookup s.edges [] (s.bindings.drop base.length) r) :
    Valid base {s with edges := r.edges,active := r.active} (⟨s.bindings,r.number⟩ :: events) := by
  obtain ⟨ordered,⟨newer,extension⟩,returned,chain⟩ := visit
  refine ⟨ih.fit,ordered,chain,?_⟩
  intro ev member
  rcases List.mem_cons.mp member with rfl | old
  · obtain ⟨suffix,full⟩ := fit_prefix ih.fit
    exact ⟨suffix,full,by simpa [full] using returned⟩
  · obtain ⟨suffix,full,earlier⟩ := ih.calls ev old
    exact ⟨suffix,full,extension ▸ path_kept s.edges newer earlier⟩

private theorem valid (run : Run base s events) : Valid base s events := by
  induction run with
  | start =>
    refine ⟨rfl,?_,trivial,?_⟩
    · intro i e h
      cases h
    · simp
  | driver _ step ih =>
    refine ⟨step_fits (fun r member => List.all_eq_true.mp (by decide : Compiled.program.all Rule.valid = true) r member)
      ih.fit step,ih.ordered,ih.active,ih.calls⟩
  | @scopedCall s events _ ih =>
    have visit := looked (hs:=s.bindings.drop base.length) ih.ordered (root_path s.edges) ih.active
    change ValidLookup _ _ _ (observe base s) at visit
    exact ih.withReturn visit
  | physicalCall _ ret ih => exact ih.withReturn (physical_lookup ret)

theorem final_path (run : Run base s events) (seen : ev ∈ events) :
    ∃ suffix, ev.bindings = base ++ suffix ∧ path s.edges ev.scope = some suffix :=
  (valid run).calls ev seen

theorem final_lookup {read : Reader} {v : View ids} {hs : List (Fin ids.length)} (live : reindex read ids = some v)
    (run : Run base s events) (seen : ev ∈ events)
    (physical : hs.map (fun i : Fin ids.length => ids[i.val]) = ev.bindings)
    (bound : readBindings (v.graph ds) hs = some ctx) :
    registry v ds base s.edges ev.scope = some ctx := by
  obtain ⟨suffix,full,recovered⟩ := final_path run seen
  simp [registry,recovered,← full,← physical,physical_bindings live hs bound]

-- A plain continuation saves the current length before appending its binder.
-- Its saved continuation restores that precise length after the nested call.
theorem enter (before : List Key) (h : Key) :
    DriverScope.Step Compiled.program (before,[.plain]) (before ++ [h],[.saved before]) :=
  .plain ⟨some .plain,false,[.push .saved,.write [.append]]⟩ (by decide) rfl rfl
    (.save (.write (.append h .done) .done))

theorem dispatch (before : List Key) :
    DriverScope.Step Compiled.program (before,[]) (before,[.plain]) :=
  .run ⟨none,false,[.push .plain]⟩ (by decide) rfl rfl (.plain .done)

theorem leave (before : List Key) (h : Key) :
    DriverScope.Step Compiled.program (before ++ [h],[.saved before]) (before,[]) := by
  apply DriverScope.Step.restore ⟨some .saved,false,[]⟩ (by decide) rfl rfl
  simpa using (Effects.done (ctx:=before) (stack:=[]) : Effects [] before [] before [])

-- The two binders share a slot but have different generations. After both
-- scopes have been visited and restored, each old ID still reads its own path.
theorem restored_siblings :
    let base : List Key := [⟨12,1⟩]
    let a : Key := ⟨5,2⟩
    let b : Key := ⟨5,3⟩
    ∃ s events, Run base s events ∧ s.bindings = base ∧ s.frames = [] ∧
      (⟨base ++ [a],1⟩ : Event) ∈ events ∧ (⟨base ++ [b],2⟩ : Event) ∈ events ∧
      path s.edges 1 = some [a] ∧ path s.edges 2 = some [b] := by
  intro base a b
  have emptyRun := Run.start (base:=base)
  have first := Run.scopedCall ((emptyRun.driver (dispatch base)).driver (enter base a))
  have restored := first.driver (leave base a)
  have second := Run.scopedCall ((restored.driver (dispatch base)).driver (enter base b))
  have ended := second.driver (leave base b)
  refine ⟨_,_,ended,rfl,rfl,?_,?_,rfl,rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_self ..

-- A concrete snapshot can replay the map by its numeric IDs. Index zero in
-- the vector denotes scope one. Duplicate edges would make that inverse
-- ambiguous, so require uniqueness when replaying without the map itself.
def snapshotEntries (edges : Edges) : Entries := fun key =>
  if key ∈ edges then some (edges.idxOf key + 1) else none

def PhysicalReturn.ofSnapshot {before : Edges} {r : Lookup}
    (unique : r.edges.Nodup) (order : ∀ i : Fin r.edges.length, r.edges[i.val].1 ≤ i.val)
    (kept : r.edges.take before.length = before)
    (adds : ∀ key ∈ r.edges.drop before.length, key ∈ activeKeys 0 r.active)
    (links : ActiveEdges (snapshotEntries r.edges) 0 r.active)
    (binds : r.active.map Prod.fst = bs) (last : activeParent 0 r.active = r.number) :
    PhysicalReturn before bs r where
  entries := snapshotEntries r.edges
  ordered := by
    intro i key row
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp row
    exact order ⟨i,bound⟩
  indexed := by
    intro i key row
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp row
    simp only [snapshotEntries,List.getElem_mem,↓reduceIte,unique.idxOf_getElem]
  inverse := by
    intro key id cell
    by_cases mem : key ∈ r.edges
    · simp only [snapshotEntries,mem,↓reduceIte,Option.some.injEq] at cell
      exact ⟨_,cell.symm,by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mem),List.getElem_idxOf]⟩
    · simp [snapshotEntries,mem] at cell
  retained := kept
  appended := adds
  links := links
  bindingsMatch := binds
  lastId := last

private abbrev firstBinder : Key := ⟨5,2⟩
private abbrev nextBinder : Key := ⟨5,3⟩
private abbrev firstEdges : Edges := [(0,firstBinder)]
private abbrev siblingEdges : Edges := [(0,firstBinder),(0,nextBinder)]
private abbrev firstReturn : Lookup := ⟨firstEdges,[(firstBinder,1)],1⟩
private abbrev siblingReturn : Lookup := ⟨siblingEdges,[(nextBinder,2)],2⟩

-- Both calls supply their physical map snapshots. Restoring the first
-- binding and entering a different generation keeps the old numeric ID.
theorem physical_siblings :
    ∃ s events, Run [] s events ∧ s.edges = siblingEdges ∧
      (⟨[firstBinder],1⟩ : Event) ∈ events ∧ (⟨[nextBinder],2⟩ : Event) ∈ events ∧
      path s.edges 1 = some [firstBinder] ∧ path s.edges 2 = some [nextBinder] := by
  have first : PhysicalReturn [] [firstBinder] firstReturn :=
    .ofSnapshot (by decide) (by decide) rfl (by decide) ⟨rfl,trivial⟩ rfl rfl
  have second : PhysicalReturn firstEdges [nextBinder] siblingReturn :=
    .ofSnapshot (by decide) (by decide) rfl (by decide) ⟨rfl,trivial⟩ rfl rfl
  have emptyRun := Run.start (base:=[])
  have initialCall := ((emptyRun.driver (dispatch [])).driver (enter [] firstBinder)).physicalCall first
  have restored := initialCall.driver (leave [] firstBinder)
  have observed := ((restored.driver (dispatch [])).driver (enter [] nextBinder)).physicalCall second
  let calls : List Event := [⟨[nextBinder],2⟩,⟨[firstBinder],1⟩]
  have stop : Run [] ⟨[],[],siblingEdges,[(nextBinder,2)]⟩ calls := observed.driver (leave [] nextBinder)
  have earlier : (⟨[firstBinder],1⟩ : Event) ∈ calls := by decide
  have later : (⟨[nextBinder],2⟩ : Event) ∈ calls := by decide
  obtain ⟨x,eq₁,p₁⟩ := final_path stop earlier
  obtain ⟨y,eq₂,p₂⟩ := final_path stop later
  obtain rfl : [firstBinder] = x := by simpa using eq₁
  obtain rfl : [nextBinder] = y := by simpa using eq₂
  exact ⟨_,_,stop,rfl,earlier,later,p₁,p₂⟩

-- These bindings and the returned number agree with the active vector. The
-- physical map assigns ID two to a sibling of ID one, not to its child.
theorem wrong_parent_refused :
    ¬ Nonempty (PhysicalReturn firstEdges [firstBinder,nextBinder]
      ⟨siblingEdges,[(firstBinder,1),(nextBinder,2)],2⟩) := by
  rintro ⟨bad⟩
  obtain ⟨i,number,row⟩ := bad.inverse bad.links.2.1
  have eq : i = 1 := by omega
  subst i
  contradiction

#print axioms physical_siblings
#print axioms wrong_parent_refused
#print axioms final_path
#print axioms final_lookup
#print axioms restored_siblings
end Omega.Strengthening.Runtime.ScopeSession
