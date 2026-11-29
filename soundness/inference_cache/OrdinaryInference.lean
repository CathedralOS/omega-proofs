import PhysicalBinderWrites
import RuntimePiComparison
import VariableWrites

namespace Omega.Strengthening.Runtime.OrdinaryInference
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Application

-- One application uses the function's inferred type, the argument's inferred
-- type and the type returned by separately inferring the function domain.
structure ApplicationReturn (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (hs : List (Fin ids.length))
    (q : Operands Key) (fnType domainType result : Key) where
  State : Type
  Levels : Type
  ops : HeadMachine.Operations State
  primitives : HeadMachine.PrimitiveReads read ops
  budget : Nat
  initial : State
  head : Key
  remaining : Nat
  last : State
  exposed : HeadMachine.normalizeFinite ids read pre ops fnType budget initial = some (head,remaining,last)
  product : read head = some (.pi q.domain q.codomain)
  domainBudget : Nat
  beforeDomain : State
  domainHead : Key
  domainLeft : Nat
  afterDomain : State
  domainLevel : Nat
  exposedDomain : HeadMachine.normalizeFinite ids read pre ops domainType domainBudget beforeDomain =
    some (domainHead,domainLeft,afterDomain)
  domainRow : read domainHead = some (.sort domainLevel)
  insertSort : Nat → State → Option (Key × State)
  carrier : Key
  afterInsert : State
  allocated : insertSort domainLevel afterDomain = some (carrier,afterInsert)
  insertedRow : read carrier = some (.sort domainLevel)
  sort : List Key → Root.SortCall State
  calls : Omega.DriverFlow.PiProgram.Calls (Root.ComparisonState State) Key Levels
  depth : Nat
  finish : Root.ComparisonState State
  comparedTypes : Root.PiReceipt read pre v ds ops sort calls depth (some (domainLeft,afterInsert)) (hs.map (fun i => ids[i.val]))
    (compared q).1 (compared q).2 carrier true finish
  substituted : (BetaReadback.Event.mk (selectedBody q) (selectedArgument q) result).Valid read

-- A child has its own observation of the same form. The parents can only
-- consume a child with the physical subject and result required by their rule.
inductive Observation (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) : List (Fin ids.length) → Key → Key → Prop where
  | reused {q : Omega.DriverFlow.Handles.Request Locals Key} :
      readBindings (v.graph ds) hs = some q.context →
      PhysicalHistory v ds (signature (v.graph ds)) limit scopes read table →
      RecordedRequest v ds limit scopes q → table q.key = some k →
      Observation read v pre ds hs q.term k
  | literal : read h = some (.sort l) → l < 2^32-1 → read k = some (.sort (l+1)) → Observation read v pre ds hs h k
  | name {ordinal : Nat} {e : DeclarationEntry} : read h = some (.constant ordinal) → pre[ordinal]? = some e →
      Observation read v pre ds hs h e.type
  | var (i j : Fin ids.length) :
      read ids[i.val] = some (.variable n) → n < hs.length →
      (hs.map (fun f => ids[f.val]))[hs.length-1-n]? = some stored →
      VariableWrites.Return read n stored ids[j.val] → Observation read v pre ds hs ids[i.val] ids[j.val]
  | pi (a : Fin ids.length) : read h = some (.pi ids[a.val] b) →
      Observation read v pre ds hs ids[a.val] x → PhysicalBinderWrites.SortReturn read ids pre x i →
      Observation read v pre ds (hs ++ [a]) b y → PhysicalBinderWrites.SortReturn read ids pre y j →
      read k = some (.sort (max i j)) → Observation read v pre ds hs h k
  | lambda (a : Fin ids.length) : read h = some (.lambda ids[a.val] b) →
      Observation read v pre ds hs ids[a.val] x → PhysicalBinderWrites.SortReturn read ids pre x i →
      Observation read v pre ds (hs ++ [a]) b y → read k = some (.pi ids[a.val] y) →
      Observation read v pre ds hs h k
  | apply (q : Operands Key) : read h = some (.apply f q.argument) →
      Observation read v pre ds hs f fnType → Observation read v pre ds hs q.argument q.argumentType →
      Observation read v pre ds hs q.domain domainType → ApplicationReturn read v pre ds hs q fnType domainType k →
      Observation read v pre ds hs h k

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))}

private theorem extended (live : reindex read ids = some v)
    (outer : readBindings (v.graph ds) hs = some ctx) (a : Fin ids.length)
    (typed : PhysicalTyping read (signature (v.graph ds)) ctx ids[a.val] x) :
    ∃ inside, readBindings (v.graph ds) (hs ++ [a]) = some inside := by
  obtain ⟨A,_,r,_,_⟩ := typed
  rw [read_bindings_snoc,outer]
  simp [(physical_readback live ds a A).mp r]

theorem applied (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (row : read h = some (.apply f q.argument))
    (fn : PhysicalTyping read (signature (v.graph ds)) ctx f fnType)
    (arg : PhysicalTyping read (signature (v.graph ds)) ctx q.argument q.argumentType)
    (event : ApplicationReturn read v pre ds hs q fnType domainType k) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k := by
  obtain ⟨fTerm,F,rf,rF,ft⟩ := fn
  obtain ⟨x,X,rx,rX,xt⟩ := arg
  obtain ⟨head,rh,reduced⟩ := HeadReduction.returns_steps live packed
    (HeadMachine.finite_returned event.primitives event.exposed) rF
  obtain ⟨A,B,rfl,rA,rB⟩ := Root.pi_parts rh event.product
  have comparison := event.comparedTypes
  rw [compared_types] at comparison
  have equal := Root.pi_receipt_converts live packed event.primitives comparison rX rA
  obtain ⟨before,after,body,argument,keepIn,keepOut,ran⟩ := event.substituted
  have replaced := BetaReadback.physical_replace keepIn keepOut ran
  rw [selected_body,selected_argument] at replaced
  refine ⟨.app fTerm x,plug x B,.app row rf rx,?_,.app ft reduced xt equal⟩
  rw [erase_plug]
  exact replaced _ _ rB rx

theorem typed (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (event : Observation read v pre ds hs h k) (outer : readBindings (v.graph ds) hs = some ctx) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k := by
  induction event generalizing ctx with
  | @reused hs limit scopes table k q bound history request hit =>
    have same : q.context = ctx := Option.some.inj (bound.symm.trans outer)
    exact same ▸ arena_handle_return live history request (Omega.DriverFlow.Handles.Compiled.hit_path hit)
      (by intro _ member; contradiction)
  | @literal h l k _ source room result =>
    refine ⟨.univ l,.univ (l+1),?_,?_,.sort⟩
    · exact .univ source
    · exact .univ result
  | name source found => exact named_result live packed found (.const source) _ (fun _ r => r)
  | var i j row bound pos returned =>
    have evidence := VariableWrites.variable_write (maps:=fun _ _ => False) live ds _ i j outer row bound pos returned
    exact (physical_typing_iff live ds _ _ _ _).mpr (typed_write evidence (by intro _ _ h; contradiction))
  | pi a row _ dom _ cod result ia ib =>
    obtain ⟨_,inner⟩ := extended live outer a (ia outer)
    exact PhysicalBinderWrites.pi_write live packed outer inner row (ia outer) dom (ib inner) cod result
  | lambda a row _ dom _ result ia ib =>
    obtain ⟨_,inner⟩ := extended live outer a (ia outer)
    exact PhysicalBinderWrites.lambda_write live packed outer inner row (ia outer) dom (ib inner) result
  | apply q row _ _ _ recorded fn arg _ =>
    exact applied live packed row (fn outer) (arg outer) recorded

#print axioms applied
#print axioms typed
end Omega.Strengthening.Runtime.OrdinaryInference
