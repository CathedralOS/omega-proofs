import RuntimeSignatureLoop

namespace Omega.Strengthening.Runtime.SignatureLoop.Example

private abbrev sortKey : Key := ⟨5,1⟩
private abbrev family : Key := ⟨7,2⟩
private abbrev witness : Key := ⟨9,3⟩
private abbrev stale : Key := ⟨9,2⟩
private abbrev assumption : DeclarationEntry := ⟨true,0,sortKey,none⟩
private abbrev definitionRow : DeclarationEntry := ⟨true,0,family,some witness⟩
private abbrev wrongBody : DeclarationEntry := ⟨true,0,family,some stale⟩

private inductive Seen where
  | sort (pre : List DeclarationEntry) (arity : Nat) (type : Key)
  | body (pre : List DeclarationEntry) (arity : Nat) (term type : Key)

-- Callbacks make a dependent row available only after its assumption.
-- State records the complete input and preserves submission order.
private def callbacks : Operations (List Seen) where
  inferSort pre arity ty state :=
    let level := if ty = sortKey then some 1 else if pre = [assumption] ∧ ty = family then some 0 else none
    (level,state ++ [.sort pre arity ty])
  checkBody pre arity term ty state :=
    (decide (pre = [assumption] ∧ term = witness ∧ ty = family),state ++ [.body pre arity term ty])

private abbrev first := Seen.sort [] 0 sortKey
private abbrev second := Seen.sort [assumption] 0 family
private abbrev checked := Seen.body [assumption] 0 witness family

theorem definition_trace : checkSignature callbacks [assumption,definitionRow] [] =
    some (.accepted [assumption,definitionRow] [first,second,checked]) := rfl

theorem accepted_prefix_reused :
    Accepted callbacks [assumption] ∧
    extendSignature callbacks [assumption] [definitionRow] [] =
      some (.accepted [assumption,definitionRow] [second,checked]) := by
  have firstRun : checkSignature callbacks [assumption] [] = some (.accepted [assumption] [first]) := rfl
  exact ⟨(extend_accepted .empty firstRun).2,rfl⟩

theorem forward_reference_stops : checkSignature callbacks [definitionRow,assumption] [] =
    some (.rejected 0 [.sort [] 0 family]) := rfl

theorem wrong_generation_stops : extendSignature callbacks [assumption] [wrongBody,assumption] [] =
    some (.rejected 1 [second,.body [assumption] 0 stale family]) := rfl

#print axioms definition_trace
#print axioms accepted_prefix_reused
#print axioms forward_reference_stops
#print axioms wrong_generation_stops
end Omega.Strengthening.Runtime.SignatureLoop.Example
