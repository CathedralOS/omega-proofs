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

def initial (base : List Key) : State := ⟨base,[],[],[]⟩

-- InferredTypes::under saves the initial length. Only the active bindings
-- following that fixed prefix enter the interner on a scoped cache request.
def observe (base : List Key) (s : State) : Lookup :=
  lookup s.edges 0 s.active (s.bindings.drop base.length)

inductive Run (base : List Key) : State → List Event → Prop where
  | start : Run base (initial base) []
  | driver : Run base s events →
      DriverScope.Step Compiled.program (s.bindings,s.frames) (bindings,frames) →
      Run base {s with bindings,frames} events
  | scopedCall : Run base s events →
      Run base {s with edges := (observe base s).edges,active := (observe base s).active}
        (⟨s.bindings,(observe base s).number⟩::events)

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
    obtain ⟨ordered,⟨newer,extension⟩,returned,chain⟩ := visit
    refine ⟨ih.fit,ordered,chain,?_⟩
    intro ev member
    rcases List.mem_cons.mp member with rfl | old
    · obtain ⟨suffix,full⟩ := fit_prefix ih.fit
      exact ⟨suffix,full,by simpa [full] using returned⟩
    · obtain ⟨suffix,full,earlier⟩ := ih.calls ev old
      exact ⟨suffix,full,extension ▸ path_kept s.edges newer earlier⟩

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
private theorem enter (before : List Key) (h : Key) :
    DriverScope.Step Compiled.program (before,[.plain]) (before ++ [h],[.saved before]) :=
  .plain ⟨some .plain,false,[.push .saved,.write [.append]]⟩ (by decide) rfl rfl
    (.save (.write (.append h .done) .done))

private theorem dispatch (before : List Key) :
    DriverScope.Step Compiled.program (before,[]) (before,[.plain]) :=
  .run ⟨none,false,[.push .plain]⟩ (by decide) rfl rfl (.plain .done)

private theorem leave (before : List Key) (h : Key) :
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

#print axioms final_path
#print axioms final_lookup
#print axioms restored_siblings
end Omega.Strengthening.Runtime.ScopeSession