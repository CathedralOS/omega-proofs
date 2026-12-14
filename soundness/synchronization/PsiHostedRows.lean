import PsiHostedGate
import PsiNativeInput

namespace Omega.Synchronization.Compiler.Hosted.Gate
open Serial Link
open NativeInput (Input boundRow)

-- The ordinary scanner forces strict mode for malformed rows and the
-- seven closed-worker tags. Only Other can carry one of these codes.
def requiresStrict : Input → Bool
  | .other t => (170 ≤ t && t ≤ 176) || t == 255
  | _ => false

-- A complete capture preserves row origins, including the difference
-- between suspension and a may-block declaration with the same tag.
-- A global obligation or missing binding can prevent capture entirely.
def route (strict captured : Bool) (rows : List (Input × Nat))
    (q : Request) (bs : List Body) (offers : Offers) (catalog : List Nat)
    (table : Bindings) (p : Installation) (live : Nat → Bool) : Outcome :=
  prepareHosted strict (rows.any fun r => requiresStrict r.1) captured
    q bs offers catalog table p live

variable {strict captured : Bool} {rows : List (Input × Nat)}
  {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {p : Installation} {live : Nat → Bool}

theorem reported_rows
    (same : captured = true → rows.map boundRow = p.bodies.flatMap Body.rows)
    (issued : route strict captured rows q bs offers catalog table p live = .reported) :
    ∀ r ∈ rows, NativeInput.reviewed r.1 = true := by
  obtain ⟨complete, _, cert⟩ := reported_iff.mp issued
  have start := (certified_safe cert ⟨fun _ => False, by simp⟩).2.2.2.1
  have ok := NativeInput.hosted_passes policy_reviewed (execution_admitted start).2.2 (same complete)
  intro r mem
  exact ((NativeInput.passes _ _).mp ok).2 _ (List.mem_map_of_mem mem)

theorem forced_refusal
    (same : captured = true → rows.map boundRow = p.bodies.flatMap Body.rows)
    {t fact} (present : (Input.other t, fact) ∈ rows)
    (forced : (170 ≤ t ∧ t ≤ 176) ∨ t = 255) :
    route strict captured rows q bs offers catalog table p live = .refused := by
  apply Classical.byContradiction
  intro runs
  have flag : (rows.any fun r => requiresStrict r.1) = true :=
    List.any_eq_true.mpr ⟨_, present, by simpa [requiresStrict] using forced⟩
  have issued := mandatory (Bool.or_eq_true _ _ |>.mpr (Or.inr flag)) runs
  have accepted := reported_rows same issued _ present
  have nz : t ≠ 0 := by
    intro h
    subst t
    exact (by decide : ¬ ((170 ≤ (0 : UInt8) ∧ (0 : UInt8) ≤ 176) ∨ (0 : UInt8) = 255)) forced
  simp [NativeInput.reviewed] at accepted

-- For a fence, the ordinary compatibility path is real. Even with the
-- right image it cannot carry the serial guarantee.
theorem fence_fallback
    (same : captured = true → rows.map boundRow = p.bodies.flatMap Body.rows)
    (bytes : q.bytes = p.bytes) (ordinary : (rows.any fun r => requiresStrict r.1) = false)
    {fact} (fence : (Input.other 76, fact) ∈ rows) :
    route false captured rows q bs offers catalog table p live = .unreported ∧
    route true captured rows q bs offers catalog table p live = .refused := by
  have failed : (captured && check reviewed p live) = false := by
    apply Bool.eq_false_iff.mpr
    intro success
    obtain ⟨complete, checked⟩ := Bool.and_eq_true _ _ |>.mp success
    exact NativeInput.refusal (List.mem_map_of_mem (f := Prod.fst) fence) (by decide)
      (NativeInput.hosted_passes policy_reviewed checked (same complete))
  simp [route, prepareHosted, fallback, bytes, failed, ordinary]

#print axioms reported_rows
#print axioms forced_refusal
#print axioms fence_fallback
end Omega.Synchronization.Compiler.Hosted.Gate
