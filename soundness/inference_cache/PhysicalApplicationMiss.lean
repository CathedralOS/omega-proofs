import ApplicationMissProtocol
import OrdinaryInference

namespace Omega.Strengthening.Runtime.OrdinaryInference.Application
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.ApplicationMiss

/-- The shared session contains the remaining normalization budget and host
    state. Insertion and substitution leave the reduction budget unchanged. -/
structure Calls (σ : Type) where
  infer : (Nat × σ) → Key → Option (Key × (Nat × σ))
  insert : Nat → σ → Option (Key × σ)
  compare : (Nat × σ) → Key → Key → Key → Option (Bool × (Nat × σ))
  replace : Key → Key → σ → Option (Key × σ)

private def product (read : Reader) (h : Key) : Option (Option (Key × Key)) :=
  (read h).map fun row => match row with | .pi d b => some (d,b) | _ => none

private def sort (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : HeadMachine.Operations σ) (st : Nat × σ) (inferred : Key) := do
  let (h,rem,s) ← HeadMachine.normalizeFinite ids read pre ops inferred st.1 st.2
  let .sort l ← read h | none
  return (l,(rem,s))

def operations (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (heads : HeadMachine.Operations σ) (p : Calls σ) : Operations (Nat × σ) Key where
  infer := p.infer
  head st h := HeadMachine.normalizeFinite ids read pre heads h st.1 st.2
  product := product read
  -- Every represented ordinary row belongs to the non-pair branch.
  pair h := (read h).map fun _ => false
  sort st _domain inferred := sort read ids pre heads st inferred
  insert st l := (p.insert l st.2).map fun (k,s) => (k,(st.1,s))
  compare := p.compare
  replace st B a := (p.replace B a st.2).map fun (k,s) => (k,(st.1,s))

def runAt (read : Reader) (ids : List Key) (pre : List DeclarationEntry) (heads : HeadMachine.Operations σ)
    (p : Calls σ) (initial : Nat × σ) (original : Key) : Option (Outcome Key × (Nat × σ)) := do
  let .apply f a ← read original | none
  run (operations read ids pre heads p) initial f a

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {hs : List (Fin ids.length)}

/-- Contracts belong to individual child operations. The compiled frames
    determine which operands and session states these contracts must cover. -/
structure Contracts (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (hs : List (Fin ids.length))
    (heads : HeadMachine.Operations σ) (p : Calls σ) where
  primitives : HeadMachine.PrimitiveReads read heads
  infer : ∀ st h k out, p.infer st h = some (k,out) → Observation read v pre ds hs h k
  insert : ∀ l s k out, p.insert l s = some (k,out) → read k = some (.sort l)
  Levels : Type
  sortCall : List Key → Root.SortCall σ
  compared : Omega.DriverFlow.PiProgram.Calls (Root.ComparisonState σ) Key Levels
  compare : ∀ st x d c out, p.compare st x d c = some (true,out) →
    ∃ depth, Root.PiReceipt read pre v ds heads sortCall compared depth (some st) (hs.map (fun i => ids[i.val])) x d c true (some out)
  replace : ∀ B a s k out, p.replace B a s = some (k,out) → (BetaReadback.Event.mk B a k).Valid read

private theorem pi_row (ok : product read h = some (some (d,b))) : read h = some (.pi d b) := by
  obtain ⟨row,found,equal⟩ := Option.map_eq_some_iff.mp ok
  cases row <;> simp_all

private theorem sort_row {heads : HeadMachine.Operations σ}
    (ok : sort read ids pre heads st inferred = some (l,out)) :
    ∃ h, HeadMachine.normalizeFinite ids read pre heads inferred st.1 st.2 = some (h,out.1,out.2) ∧ read h = some (.sort l) := by
  obtain ⟨⟨h,rem,s⟩,norm,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,row,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases t <;> simp_all

theorem observed (contracts : Contracts read v pre ds hs heads p)
    (ok : runAt read ids pre heads p initial h = some (.returned k,last)) :
    Observation read v pre ds hs h k := by
  obtain ⟨t,row,run⟩ := Option.bind_eq_some_iff.mp ok
  cases t <;> try contradiction
  case apply f a =>
    obtain ⟨F,s₁,head,s₂,D,B,X,s₃,I,s₄,l,s₅,carrier,s₆,s₇,fn,expose,pi,_,arg,domain,sorted,allocated,compared,sub⟩ :=
      Omega.DriverFlow.ApplicationMiss.returned run
    obtain ⟨h₂,norm,asSort⟩ := sort_row sorted
    obtain ⟨⟨c,after⟩,inserted,eq⟩ := Option.map_eq_some_iff.mp allocated
    change (c,s₅.1,after) = (carrier,s₆) at eq
    cases eq
    obtain ⟨depth,decision⟩ := contracts.compare _ _ _ _ _ compared
    obtain ⟨⟨result,stop⟩,replaced,eq⟩ := Option.map_eq_some_iff.mp sub
    change (result,s₇.1,stop) = (k,last) at eq
    cases eq
    let q : Omega.DriverFlow.Application.Operands Key := ⟨D,B,a,X⟩
    refine .apply q row (contracts.infer _ _ _ _ fn) (contracts.infer _ _ _ _ arg)
      (contracts.infer _ _ _ _ domain) ?_
    exact {
      State := _, Levels := contracts.Levels, ops := heads, primitives := contracts.primitives,
      budget := s₁.1, initial := s₁.2, head := head, remaining := s₂.1, last := s₂.2,
      exposed := expose, product := pi_row pi,
      domainBudget := s₄.1, beforeDomain := s₄.2, domainHead := h₂, domainLeft := s₅.1, afterDomain := s₅.2,
      domainLevel := l, exposedDomain := norm, domainRow := asSort, insertSort := p.insert,
      carrier := carrier, afterInsert := after, allocated := inserted, insertedRow := contracts.insert _ _ _ _ inserted,
      sort := contracts.sortCall, calls := contracts.compared, depth := depth, finish := some s₇,
      comparedTypes := decision, substituted := contracts.replace _ _ _ _ _ replaced }

theorem typed_result (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (bindings : readBindings (v.graph ds) hs = some ctx) (contracts : Contracts read v pre ds hs heads p)
    (ok : runAt read ids pre heads p initial h = some (.returned k,last)) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k :=
  typed live packed (observed contracts ok) bindings

#print axioms observed
#print axioms typed_result
end Omega.Strengthening.Runtime.OrdinaryInference.Application
