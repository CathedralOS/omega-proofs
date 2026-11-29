import Certificate
import Binding

namespace Omega.BinderCertificate
open BinderSemantics BinderComposition BinderLeaves Omega.KeyTable Omega.KeyFraming

-- Read the fragment only when the wire signature consists of ordinary opaque
-- declarations without universe formals and the local context is empty.
def binderStatement (readTy : Tree P → Option Closed) (j : KeyFraming.Statement (Tree P)) :
    Option BinderCertificate.Statement := do
  guard (j.1.val == 0 && j.2.2.1.isEmpty)
  let sig ← j.2.1.mapM fun (arity,ty,body,kind) => do
    guard (arity.val == 0 && body.isNone)
    match kind with
    | .ordinary => readTy ty
    | _ => none
  let expected ← readTy j.2.2.2.2
  return ⟨sig,expected⟩

theorem matching_keys {codec : RowCodec P Bytes} (pr : Prefix codec) (arena : Arena P A K)
    (start : A) (a b : Encoding P) (oa : Ordered codec a.rows) (ob : Ordered codec b.rows)
    (ra : a.rows.length ≤ arena.room start) (rb : b.rows.length ≤ arena.room start)
    (sameBytes : a.bytes = b.bytes) (readTy : Tree P → Option Closed)
    (received requested : BinderCertificate.Statement)
    (ha : a.statement.bind (binderStatement readTy) = some received)
    (hb : b.statement.bind (binderStatement readTy) = some requested) :
    received = requested := by
  rw [← Omega.KeyBinding.read_after_write pr arena start a oa ra, sameBytes,
      Omega.KeyBinding.read_after_write pr arena start b ob rb,hb] at ha
  exact (Option.some.inj ha).symm

theorem witness_at_requested_key {codec : RowCodec P Bytes} (pr : Prefix codec) (arena : Arena P A K)
    (start : A) (a b : Encoding P) (oa : Ordered codec a.rows) (ob : Ordered codec b.rows)
    (ra : a.rows.length ≤ arena.room start) (rb : b.rows.length ≤ arena.room start)
    (sameBytes : a.bytes = b.bytes) (readTy : Tree P → Option Closed)
    (received requested : BinderCertificate.Statement)
    (ha : a.statement.bind (binderStatement readTy) = some received)
    (hb : b.statement.bind (binderStatement readTy) = some requested)
    (backend : Backend Leaf) (index policy : Nat) (permitted : Nat → Prop)
    (rest : Vertex → List Vertex) (otherRoots visited : List Vertex)
    (walk : Omega.Closure.Run (edges index rest) [] (.witness :: otherRoots) visited)
    (grants : ∀ v ∈ visited, atDecl (fun _ => True) v → atDecl permitted v)
    (accepted : checkWitness backend received index policy = some true)
    (m : Model V) (ι : Interpret V) (p : Nat → Nat) (w : Nat → V)
    (premises : ∀ i ty, permitted i → requested.signature[i]? = some ty →
      Mem m (meaning ι p) ty Fin.elim0 (w i)) :
    permitted index ∧ Mem m (meaning ι p) requested.expected Fin.elim0 (w index) :=
  requested_from_grants backend received requested index policy (fun _ => True) permitted trivial rest
    otherRoots visited walk grants (matching_keys pr arena start a b oa ob ra rb sameBytes readTy _ _ ha hb)
    accepted m ι p w premises

#print axioms matching_keys
#print axioms witness_at_requested_key
end Omega.BinderCertificate
