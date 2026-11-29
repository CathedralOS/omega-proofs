import ScopedInference

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph OrdinaryInference Omega.DriverFlow Handles

abbrev ScopePairs := List (List Key × Nat)

def acceptsScopes (seen : ScopeLookup) (pairs : ScopePairs) : Prop :=
  ∀ p ∈ pairs, seen p.1 p.2 = true

-- A successful scheduler step reads finitely many answers from its child
-- callback. Scope replay records stack/ID pairs; inference call trees record
-- the entire child input and return, including both cache tables.
namespace FiniteCallSupport

def Support (accept : Query → Item → Prop) (base : Query) (P : Query → Prop) : Prop :=
  ∃ observations : List Item, (∀ item ∈ observations, accept base item) ∧
    ∀ candidate, (∀ item ∈ observations, accept candidate item) → P candidate

variable {accept : Query → Item → Prop} {base : Query}

theorem unconditional {P : Query → Prop} (p : ∀ seen, P seen) : Support accept base P :=
  ⟨[],by simp,fun seen _ => p seen⟩

private theorem transform (h : Support accept base P) (f : ∀ seen, P seen → Q seen) : Support accept base Q := by
  obtain ⟨pairs,old,all⟩ := h
  exact ⟨pairs,old,fun seen seenAll => f seen (all seen seenAll)⟩

theorem combine (h : Support accept base P) (k : Support accept base Q)
    (f : ∀ seen, P seen → Q seen → R seen) : Support accept base R := by
  obtain ⟨xs,hx,px⟩ := h
  obtain ⟨ys,hy,py⟩ := k
  refine ⟨xs++ys,?_,?_⟩
  · intro p mem
    exact (List.mem_append.mp mem).elim (hx p) (hy p)
  · intro seen ok
    exact f seen (px seen fun p mem => ok p (List.mem_append_left _ mem))
      (py seen fun p mem => ok p (List.mem_append_right _ mem))

def AtChild {n σ} (accept : Query → Item → Prop) (base : Query) (old : Child n σ) (newChild : Query → Child n σ) :=
  ∀ {hs h st k next}, old hs h st = some (k,next) →
    Support accept base (fun seen => newChild seen hs h st = some (k,next))

private def AtFrame (accept : Query → Item → Prop) (base : Query) (p : EStateM E S A) (q : Query → EStateM E S A) : Prop :=
  ∀ {st a last}, p st = .ok a last → Support accept base (fun seen => q seen st = .ok a last)

private theorem fixed_frame (p : EStateM E S A) : AtFrame accept base p (fun _ => p) :=
  fun ok => unconditional (fun _ => ok)

private theorem bind_frame {p : EStateM E S A} {q : Query → EStateM E S A}
    {f : A → EStateM E S B} {g : Query → A → EStateM E S B}
    (first : AtFrame accept base p q) (thenDo : ∀ a, AtFrame accept base (f a) (fun seen => g seen a)) :
    AtFrame accept base (p >>= f) (fun seen => q seen >>= g seen) := by
  intro st b last ok
  cases ran : p st with
  | error => simp [bind,EStateM.bind,ran] at ok
  | ok a next =>
    have after : f a next = .ok b last := by simpa [bind,EStateM.bind,ran] using ok
    exact combine (first ran) (thenDo a after) fun seen r t => by simpa [bind,EStateM.bind,r] using t

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry} {ops : Operations σ}
  {old : Child ids.length σ} {newChild : Query → Child ids.length σ}

-- This form of the private binder callback is definitionally equal to the
-- adapter used by the compiled binder programs.
private def callback (f : S → Option (A × S)) : EStateM Unit (Option S) A
  | none => .error () none
  | some s => match f s with
    | some (k,next) => .ok k (some next)
    | none => .error () none

private theorem child_frame (children : AtChild accept base old newChild) (t : Key) :
    AtFrame accept base (BinderProgram.child (RecursiveBinder.operations ids read pre ops.heads (allocate ops) old) t)
      (fun seen => BinderProgram.child (RecursiveBinder.operations ids read pre ops.heads (allocate ops) (newChild seen)) t) := by
  change AtFrame accept base (BinderProgram.liftWorld (fun xs => callback (old xs t)))
    (fun seen => BinderProgram.liftWorld (fun xs => callback (newChild seen xs t)))
  intro frame k next ok
  rcases frame with ⟨xs,_ | s⟩
  · contradiction
  · cases ran : old xs t s with
    | none => simp [BinderProgram.liftWorld,callback,ran] at ok
    | some pair =>
      obtain ⟨key,after⟩ := pair
      simp [BinderProgram.liftWorld,callback,ran] at ok
      exact transform (children ran) fun seen again => by simpa [BinderProgram.liftWorld,callback,again] using ok

private theorem binder_support (children : AtChild accept base old newChild)
    (done : RecursiveBinder.runAt ids read pre ops.heads (allocate ops) old hs h st = some (k,last)) :
    Support accept base (fun seen => RecursiveBinder.runAt ids read pre ops.heads (allocate ops) (newChild seen) hs h st =
      some (k,last)) := by
  let small := RecursiveBinder.operations ids read pre ops.heads (allocate ops) old
  let big seen := RecursiveBinder.operations ids read pre ops.heads (allocate ops) (newChild seen)
  have pi (a : Fin ids.length) (b : Key) :
      AtFrame accept base (BinderProgram.pi ids small a b) (fun seen => BinderProgram.pi ids (big seen) a b) := by
    unfold BinderProgram.pi
    repeat' first | exact fixed_frame _ | exact child_frame children _ | apply bind_frame | intro
  have lam (a : Fin ids.length) (b : Key) :
      AtFrame accept base (BinderProgram.lambda ids small a b) (fun seen => BinderProgram.lambda ids (big seen) a b) := by
    unfold BinderProgram.lambda
    repeat' first | exact fixed_frame _ | exact child_frame children _ | apply bind_frame | intro
  obtain ⟨result,selected,finish⟩ := Option.bind_eq_some_iff.mp done
  cases result with
  | error => contradiction
  | ok value frame =>
    obtain ⟨row,rr,body⟩ := Option.bind_eq_some_iff.mp selected
    cases row <;> try contradiction
    all_goals
      obtain ⟨a,ranked,ok⟩ := Option.bind_eq_some_iff.mp body
      have ok' := Option.some.inj ok
      first | have dep := pi a _ ok' | have dep := lam a _ ok'
      apply transform dep
      intro seen again
      refine Option.bind_eq_some_iff.mpr ⟨.ok value frame,?_,finish⟩
      refine Option.bind_eq_some_iff.mpr ⟨_,rr,?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨a,ranked,congrArg some again⟩

private theorem app_support (children : AtChild accept base old newChild)
    (done : applied read ids pre ops old hs h st = some (k,last)) :
    Support accept base (fun seen => applied read ids pre ops (newChild seen) hs h st = some (k,last)) := by
  obtain ⟨⟨result,after⟩,selected,finish⟩ := Option.bind_eq_some_iff.mp done
  cases result <;> try contradiction
  case returned value =>
    obtain ⟨row,rr,body⟩ := Option.bind_eq_some_iff.mp selected
    cases row <;> try contradiction
    case apply f a =>
      let small := Application.operations read ids pre ops.heads (app ids ops old hs)
      let big seen := Application.operations read ids pre ops.heads (app ids ops (newChild seen) hs)
      obtain ⟨F,s₁,head,s₂,D,B,X,s₃,I,s₄,l,s₅,c,s₆,s₇,fn,whnf,pi,pair,arg,dom,sort,ins,cmp,sub⟩ :=
        ApplicationMiss.returned (ops:=small) body
      have two := combine (children fn) (children arg) (fun _ x y => And.intro x y)
      apply combine two (children dom)
      intro seen ⟨fn',arg'⟩ dom'
      refine Option.bind_eq_some_iff.mpr ⟨(.returned value,after),Option.bind_eq_some_iff.mpr ⟨_,rr,?_⟩,finish⟩
      change ApplicationMiss.run (big seen) st f a = _
      change (big seen).infer st f = _ at fn'
      change (big seen).infer s₂ a = _ at arg'
      change (big seen).infer s₃ D = _ at dom'
      change (big seen).head _ _ = _ at whnf
      change (big seen).product _ = _ at pi
      change (big seen).pair _ = _ at pair
      change (big seen).sort s₄ D I = _ at sort
      change (big seen).insert _ _ = _ at ins
      change (big seen).compare _ _ _ _ = _ at cmp
      change (big seen).replace _ _ _ = _ at sub
      simp [ApplicationMiss.run,fn',whnf,pi,pair,arg',dom',sort,ins,cmp,sub]

private theorem dispatch_support (children : AtChild accept base old newChild)
    (done : dispatch read ids pre ops old hs h row st = some (k,last)) :
    Support accept base (fun seen => dispatch read ids pre ops (newChild seen) hs h row st = some (k,last)) := by
  obtain ⟨i,ranked,ok⟩ := Option.bind_eq_some_iff.mp done
  apply transform _ (fun seen ran => Option.bind_eq_some_iff.mpr ⟨i,ranked,ran⟩)
  cases row <;> first | exact unconditional (fun _ => ok) | exact binder_support children ok | exact app_support children ok

variable {mops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)}
  {source : Child ids.length (σ × Table Key)} {candidate : Query → Child ids.length (σ × Table Key)}

private theorem fresh_support (children : AtChild accept base source candidate)
    (done : freshBody read ids pre mops source hs keys h row table st = some result) :
    Support accept base (fun seen => freshBody read ids pre mops (candidate seen) hs keys h row table st = some result) := by
  obtain ⟨u,ok,tail⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨k,next⟩,ran,finish⟩ := Option.bind_eq_some_iff.mp tail
  exact transform (dispatch_support children ran) fun _ again => Option.bind_eq_some_iff.mpr
    ⟨u,ok,Option.bind_eq_some_iff.mpr ⟨(k,next),again,finish⟩⟩

theorem cached_support (children : AtChild accept base source candidate)
    (ran : cachedStep read ids pre mops cache source hs h st = some result) :
    Support accept base (fun seen => cachedStep read ids pre mops cache (candidate seen) hs h st = some result) := by
  cases sel : LeafCache.selectedScope cache (hs.map (fun i => ids[i.val])) h (st.1,st.2.1) with
  | mk scope start =>
    cases (SharedCache.execution sel).mp ran with
    | hit found => exact unconditional (fun _ => (SharedCache.execution sel).mpr (.hit found))
    | stored miss row body => exact transform (fresh_support children body) fun _ again =>
        (SharedCache.execution sel).mpr (.stored miss row again)
    | refused miss row body => exact transform (fresh_support children body) fun _ again =>
        (SharedCache.execution sel).mpr (.refused miss row again)

end FiniteCallSupport

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry}
  {mops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)}

-- Every accepted open request contributes its actual binding sequence and
-- the scope returned by its own cache call. A closed request contributes none.
theorem scoped_finite (depth : Nat) {hs h st k last}
    (done : scopeReplay read ids pre mops cache base depth hs h st = some (k,last)) :
    ∃ pairs : ScopePairs, acceptsScopes base pairs ∧ ∀ seen, acceptsScopes seen pairs →
      scopeReplay read ids pre mops cache seen depth hs h st = some (k,last) := by
  induction depth generalizing hs h st k last with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨u,guarded,ret⟩ := Option.bind_eq_some_iff.mp tail
    let keys := hs.map (fun i => ids[i.val])
    let closed := cache.required h (st.1,st.2.1) == some 0
    have pass : (closed || base keys r.scope) = true := by
      by_cases ok : (closed || base keys r.scope) = true
      · exact ok
      change (guard ((closed || base keys r.scope) = true) : Option Unit) = some u at guarded
      simp [guard,ok] at guarded
    let accepts := fun (seen : ScopeLookup) (p : List Key × Nat) => seen p.1 p.2 = true
    have gate : FiniteCallSupport.Support accepts base (fun seen => (closed || seen keys r.scope) = true) := by
      cases flag : closed with
      | true => exact FiniteCallSupport.unconditional (by simp)
      | false =>
        have accept : base keys r.scope = true := by simpa [flag] using pass
        refine ⟨[(keys,r.scope)],?_,?_⟩
        · intro p mem; obtain rfl := List.mem_singleton.mp mem; exact accept
        · intro seen admits; simpa [flag] using admits (keys,r.scope) (by simp)
    have calls : FiniteCallSupport.AtChild accepts base (scopeReplay read ids pre mops cache base n)
        (fun seen => scopeReplay read ids pre mops cache seen n) := @ih
    apply FiniteCallSupport.combine (FiniteCallSupport.cached_support calls ran) gate
    intro seen replay pass'
    refine Option.bind_eq_some_iff.mpr ⟨r,replay,Option.bind_eq_some_iff.mpr ⟨u,?_,ret⟩⟩
    change (guard ((closed || seen keys r.scope) = true) : Option Unit) = some u
    cases u; simp [guard,pass']

def listedScopes (pairs : ScopePairs) : ScopeLookup := fun keys scope => decide ((keys,scope) ∈ pairs)

theorem memoized_finite (depth : Nat) {hs h st k last}
    (done : memoized read ids pre mops cache depth hs h st = some (k,last)) :
    ∃ pairs : ScopePairs, scopeReplay read ids pre mops cache (listedScopes pairs) depth hs h st = some (k,last) := by
  rw [← scoped_all depth] at done
  obtain ⟨pairs,_,replay⟩ := scoped_finite depth done
  exact ⟨pairs,replay _ (fun ⟨_,_⟩ mem => decide_eq_true mem)⟩

-- For an open cache hit, the one pair is also necessary. No child
-- inference or fresh write is involved. Scope selection can update the heap.
theorem open_hit_replay (depth : Nat) (hs : List (Fin ids.length))
    {h : Key} {scope : Nat} {st : Nat × σ × Table Key} {next : Nat × σ}
    (selected : LeafCache.selectedScope cache (hs.map (fun i => ids[i.val])) h (st.1,st.2.1) = (scope,next))
    (openTerm : (cache.required h (st.1,st.2.1) == some 0) = false)
    (found : st.2.2 (scope,h) = some k) (seen : ScopeLookup) :
    scopeReplay read ids pre mops cache seen (depth+1) hs h st =
      if seen (hs.map (fun i => ids[i.val])) scope then some (k,next.1,next.2,st.2.2) else none := by
  have hit : cachedStep read ids pre mops cache (scopeReplay read ids pre mops cache seen depth) hs h st =
      some ⟨scope,next,st.2.2,.hit k⟩ := (SharedCache.execution selected).mpr (.hit found)
  rw [scopeReplay]
  simp only [hit,openTerm,Bool.false_or]
  change (guard (seen (hs.map (fun i => ids[i.val])) scope = true) >>= fun _ => some (k,next.1,next.2,st.2.2)) = _
  cases seen (hs.map (fun i => ids[i.val])) scope <;> rfl

section
-- The table already contains this query under scope seven. One observer uses
-- the wrong binder and another uses the correct binder with the wrong scope.
private abbrev binder : Key := ⟨1,1⟩
private abbrev subject : Key := ⟨2,1⟩
private abbrev resultKey : Key := ⟨3,1⟩
private abbrev testCache : LeafCache.Primitives (Nat × Unit) :=
  { required := fun _ _ => some 1, scope := fun _ s => (7,s), read := fun _ _ => none,
    shift := fun _ _ _ => none, insertSort := fun _ _ => none, instantiate := fun _ s => (.error 0,s) }

example (op : Operations (Unit × Table Key)) :
    let st := (12,(), put (fun _ => none) (7,subject) resultKey)
    let run := fun log => scopeReplay (fun _ => none) [binder] [] op testCache (listedScopes log) 1 [0] subject st
    run [([binder],7)] = some (resultKey,st) ∧ run [([],7),([binder],8)] = none := by
  exact ⟨rfl,rfl⟩
end

#print axioms open_hit_replay
#print axioms scoped_finite
#print axioms memoized_finite
end Omega.Strengthening.Runtime.RecursiveInference
