import RecursiveInference

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {ops : Operations σ} {child : Child ids.length σ}

/-- Each recursive inference starts in the state returned by the preceding
    operation. The three child calls all use the application's binder prefix. -/
theorem application_history (G : σ → Prop) (e : Effects read v pre ds ops)
    (bound : readBindings (v.graph ds) hs = some ctx) (initial : G st.2)
    (children : ∀ {xs h s k last ctx}, readBindings (v.graph ds) xs = some ctx → G s.2 →
      child xs h s = some (k,last) → Observation read v pre ds xs h k ∧ G last.2)
    (head : ∀ {h fuel s out rem next}, G s →
      HeadMachine.normalizeFinite ids read pre ops.heads h fuel s = some (out,rem,next) → G next)
    (insert : ∀ {l s k next}, G s → ops.leaves.insertSort l s = some (k,next) → G next)
    (compare : ∀ {bs s x d c next}, G s.2 → ops.compare bs s x d c = some (true,next) → G next.2)
    (replace : ∀ {B a s k next}, G s → ops.replace B a s = some (k,next) → G next)
    (done : applied read ids pre ops child hs h st = some (k,last)) :
    Observation read v pre ds hs h k ∧ G last.2 := by
  obtain ⟨⟨answer,after⟩,computed,ret⟩ := Option.bind_eq_some_iff.mp done
  cases answer <;> try contradiction
  cases ret
  obtain ⟨r,row,run⟩ := Option.bind_eq_some_iff.mp computed
  cases r <;> try contradiction
  case apply f a =>
    obtain ⟨F,s₁,fnHead,s₂,D,B,X,s₃,I,s₄,l,s₅,c,s₆,s₇,fn,exposed,pi,_,arg,domain,sorted,allocated,compared,sub⟩ :=
      Omega.DriverFlow.ApplicationMiss.returned run
    obtain ⟨callee,g₁⟩ := children bound initial fn
    obtain ⟨argument,g₃⟩ := children bound (head g₁ exposed) arg
    obtain ⟨domainObs,g₄⟩ := children bound g₃ domain

    have sortResult : ∃ u, HeadMachine.normalizeFinite ids read pre ops.heads I s₄.1 s₄.2 =
        some (u,s₅.1,s₅.2) ∧ read u = some (.sort l) := by
      obtain ⟨⟨u,rem,heap⟩,norm,rest⟩ := Option.bind_eq_some_iff.mp sorted
      obtain ⟨t,found,ret⟩ := Option.bind_eq_some_iff.mp rest
      cases t <;> simp_all
    obtain ⟨u,norm,asSort⟩ := sortResult
    obtain ⟨⟨carrier,afterInsert⟩,ins,eq⟩ := Option.map_eq_some_iff.mp allocated
    change (carrier,s₅.1,afterInsert) = (c,s₆) at eq
    cases eq
    have g₆ : G afterInsert := insert (head g₄ norm) ins
    have g₇ : G s₇.2 := compare (s:=(s₅.1,afterInsert)) g₆ compared
    obtain ⟨⟨result,afterSub⟩,replaced,eq⟩ := Option.map_eq_some_iff.mp sub
    change (result,s₇.1,afterSub) = (k,last) at eq
    cases eq
    refine ⟨?_,replace g₇ replaced⟩
    let q : Omega.DriverFlow.Application.Operands Key := ⟨D,B,a,X⟩
    obtain ⟨depth,receipt⟩ := e.comparison compared
    refine .apply q row callee argument domainObs ?_
    have product : read fnHead = some (.pi D B) := by
      obtain ⟨r,found,eq⟩ := Option.map_eq_some_iff.mp pi
      cases r <;> simp_all
    exact {
      State := σ, Levels := e.Levels, ops := ops.heads, primitives := e.heads,
      budget := s₁.1, initial := s₁.2, head := fnHead, remaining := s₂.1, last := s₂.2,
      exposed := exposed, product := product, domainBudget := s₄.1, beforeDomain := s₄.2,
      domainHead := u, domainLeft := s₅.1, afterDomain := s₅.2, domainLevel := l,
      exposedDomain := norm, domainRow := asSort, insertSort := ops.leaves.insertSort,
      carrier := c, afterInsert := afterInsert, allocated := ins, insertedRow := (e.leaves.inserted ins).2,
      sort := e.sortCall, calls := e.compared, depth := depth, finish := some s₇,
      comparedTypes := receipt, substituted := e.substituted replaced }

#print axioms application_history
end Omega.Strengthening.Runtime.RecursiveInference
