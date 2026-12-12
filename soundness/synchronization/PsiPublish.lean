import PsiSaved

namespace Omega.Synchronization.Psi

-- Either evidence producer may supply the compact form. Read all of it,
-- require exactly one complete worker and revalidate the actual output.
def publish (source compact ranks : ByteArray) : Option ByteArray :=
  if source.size ≤ 1024 ∧ compact.size ≤ 138 ∧ ranks.size = 15 then
    match reference? source with
    | some [row] =>
      let image := ByteArray.mk (savedImage row).toArray
      if launch [row] compact.data.toList ranks.data.toList &&
         (validateBytes source image ranks).isSome then some image else none
    | _ => none
  else none

theorem publish_exact {source compact ranks image : ByteArray}
    (success : publish source compact ranks = some image) :
    ∃ row, reference? source = some [row] ∧
      encode [row] = compact.data.toList ∧ savedImage row = image.data.toList ∧
      validateBytes source image ranks = some row ∧ admitted ⟨[row], ranks.data.toList⟩ := by
  unfold publish at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  rename_i row parsed
  dsimp only at success
  split at success <;> try contradiction
  rename_i checks
  cases success
  simp only [Bool.and_eq_true] at checks
  obtain ⟨launched, valid⟩ := checks
  obtain ⟨r, actual⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨same, exactBytes, admittedRow, _⟩ := saved_refines actual
  have eq : row = r := by simpa [parsed] using same
  subst r
  exact ⟨row, parsed, ((launch_exact _ _ _).mp launched).1, exactBytes, actual, admittedRow⟩

#print axioms publish_exact
end Omega.Synchronization.Psi
