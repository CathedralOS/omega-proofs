import Plug
import Grants

namespace Omega.IotaFormation.GrantTrees
open Omega.TermSubstitution
open Omega.FamilyType
open Omega.FamilyType.Grants

-- The tag retains the constant ordinal and its level arguments. Only the
-- ordinal determines whether this term adds an edge to the grant graph.
def sees (names : Nat → Nat → Bool) (q : Nat) : Tree → Prop
  | .var _ => False
  | .node tag _ _ children => names tag q = true ∨ ∃ i, sees names q (children i)

variable {names : Nat → Nat → Bool}

theorem lift_preserves (t : Tree) (cut amount : Nat) :
    sees names q (lift t cut amount) ↔ sees names q t := by
  induction t generalizing cut with
  | var => simp [lift,sees]
  | node tag n bs cs ih =>
    simp only [lift,sees]
    exact or_congr Iff.rfl (exists_congr fun i => ih i (cut+bs i))

private theorem at_atom : sees names q (atom z) ↔ names z q = true := by
  simp [atom,sees]

private theorem at_two (clear : names z q = false) :
    sees names q (two z a b x y) ↔ sees names q x ∨ sees names q y := by
  simp only [two,sees,clear,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨i,h⟩
    split at h <;> first | exact Or.inl h | exact Or.inr h
  · rintro (hx|hy)
    · exact ⟨0,hx⟩
    · exact ⟨1,hy⟩

structure Layout where
  domain : Nat → Tree
  names : Nat → Nat → Bool
  global : Nat → List Nat → Nat
  sort : Nat → Nat
  app : Nat
  piTag : Nat
  globalName : ∀ k ls q, names (global k ls) q = (k == q)
  sortName : ∀ l q, names (sort l) q = false
  appName : ∀ q, names app q = false
  piName : ∀ q, names piTag q = false

def realize (l : Layout) : E → Tree
  | .domain i => l.domain i
  | .var i => .var i
  | .const k ls => atom (l.global k ls)
  | .sortParam u => atom (l.sort u)
  | .app f x => two l.app 0 0 (realize l f) (realize l x)
  | .pi a b => two l.piTag 0 1 (realize l a) (realize l b)
  | .shift c a t => lift (realize l t) c a

theorem occurrence (l : Layout) (domainNames : Nat → Nat → Bool)
    (domains : ∀ i q, sees l.names q (l.domain i) ↔ domainNames i q = true) (q : Nat) (t : E) :
    sees l.names q (realize l t) ↔ mentions domainNames q t = true := by
  induction t with
  | domain i => exact domains i q
  | var => simp [realize,sees,mentions]
  | const => simp [realize,at_atom,mentions,l.globalName]
  | sortParam => simp [realize,at_atom,mentions,l.sortName]
  | app _ _ f x => simp [realize,at_two (l.appName q),mentions,f,x]
  | pi _ _ a b => simp [realize,at_two (l.piName q),mentions,a,b]
  | shift _ _ _ ih => simpa only [realize,lift_preserves,mentions] using ih

theorem sibling_trees (l : Layout) (q : Nat) (base lvl : Nat) (params minors : List E)
    (indices : List (List E)) (left right : Fin indices.length) :
    sees l.names q (realize l (recursorType base lvl params minors indices left)) ↔
    sees l.names q (realize l (recursorType base lvl params minors indices right)) := by
  classical
  let domainNames := fun i q => decide (sees l.names q (l.domain i))
  have exactDomains : ∀ i q, sees l.names q (l.domain i) ↔ domainNames i q = true := by
    intro i q; simp [domainNames]
  simp only [occurrence l domainNames exactDomains, shared_mentions]

#print axioms lift_preserves
#print axioms occurrence
#print axioms sibling_trees
end Omega.IotaFormation.GrantTrees
