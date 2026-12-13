import PsiNative

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

def intact (code : Bytes) : CPU → Prop
  | .run past bytes _ _ _ => past.reverse ++ bytes = code
  | .exited => True

private theorem forward {s v : CPU} {code : Bytes}
    (valid : intact code s) (go : tick s = some (false, v)) :
    intact code v := by
  cases s with
  | exited => contradiction
  | run past bytes r cf edi =>
    change past.reverse ++ bytes = code at valid
    subst code
    simp only [tick] at go
    repeat' first | contradiction | split at go
    all_goals
      cases Option.some.inj go <;> simp [intact, List.append_assoc]


variable {env : AdmittedEnvironment} {a : NativeArtifact} {s : CPU}

theorem code_identity (path : NativeReachable env a s) :
    ∃ row, Certified a row ∧ intact (text row) s := by
  induction path with
  | launch opened =>
    obtain ⟨row, valid, rfl⟩ := authorize_exact.mp opened
    exact ⟨row, valid, (certified_bytes valid).2.1⟩
  | advance before step ih =>
    obtain ⟨row, valid, prior⟩ := ih
    rcases (native_safe before).2.1 with rfl | ⟨v, go⟩
    · contradiction
    rw [go] at step
    cases Option.some.inj step
    exact ⟨row, valid, forward prior go⟩

-- At every reachable RIP each remaining byte comes from that address
-- in the admitted page, regardless of the initial register contents.
theorem fetch_identity {past bytes : Bytes} {r cf arg}
    (path : NativeReachable env a (.run past bytes r cf arg))
    (i : Nat) (h : i < bytes.length) :
    Elf.loaded a.elf (Elf.entry a.elf + (past.length + i)) = some bytes[i] := by
  obtain ⟨row, cert, same⟩ := code_identity path
  change past.reverse ++ bytes = text row at same
  have loaded := (certified_bytes cert).2.2
  rw [← same] at loaded
  have offset : past.reverse.length ≤ past.length + i := by simp
  have atByte := loaded (past.length + i) (by simp [h])
  simpa [List.getElem_append_right offset] using atByte

#print axioms code_identity
#print axioms fetch_identity

end Omega.Synchronization.X64
