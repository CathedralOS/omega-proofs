import PsiCompilerLower

namespace Omega.Synchronization.Compiler
open Psi

structure OmegaProgram where
  source : ByteArray
  generation : ByteArray

-- Expected source and epoch are deployment inputs, supplied separately
-- from the untrusted executable file. No reference or rank oracle.
structure Executable where
  expected : OmegaProgram
  file : Bytes

def ranks : Bytes := List.replicate 15 0

def payload (p : OmegaProgram) (body : Body) : V3.Payload :=
  ⟨.compact, p.generation, reference body, ⟨(encode [lower body]).toArray⟩⟩

-- Reuse the injective v3 framing to bind even source-only edits. The
-- inner evidence carries the entire reference and actual worker image.
def envelope (p : OmegaProgram) (cert : Bytes) : Bytes :=
  [79, 77, 71, 83, 89, 78, 67, 6] ++
    V3.certificate ⟨.compact, p.generation, p.source, ⟨cert.toArray⟩⟩ ranks

def elaborate (p : OmegaProgram) : Option V3.Payload := do
  let body ← extract p.source
  let input := payload p body
  guard (reference? input.source = some [lower body])
  return input

-- A producer proposes only the image. Compilation succeeds only after
-- independent source reconstruction, exact translation and v3 issuance.
def compile (p : OmegaProgram) (proposal : ByteArray) : Option Executable := do
  let input ← elaborate p
  guard (proposal = input.image)
  let cert ← V3.issue input ranks
  return ⟨p, envelope p cert⟩

def CompilesSuccessfully (p : OmegaProgram) (e : Executable) : Prop :=
  ∃ proposal, compile p proposal = some e

-- Execution never issues missing evidence. It compares the full file to
-- the unique expected encoding, then rechecks the inner proof at start.
def load (e : Executable) : Option V3.ProductionArtifact := do
  let input ← elaborate e.expected
  let cert := V3.certificate input ranks
  guard (e.file = envelope e.expected cert)
  let artifact : V3.ProductionArtifact := ⟨input, some cert⟩
  let _ ← V3.start artifact
  return artifact

variable {p q : OmegaProgram} {e : Executable} {a : V3.ProductionArtifact}
variable {proposal : ByteArray} {input : V3.Payload}

theorem elaborated (ok : elaborate p = some input) :
    ∃ body, extract p.source = some body ∧ input = payload p body ∧
      reference? input.source = some [lower body] := by
  obtain ⟨body, source, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, exactRows, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  simp [guard, failure] at exactRows
  exact ⟨body, source, rfl, exactRows⟩

theorem compile_exact (ok : compile p proposal = some e) :
    e.expected = p ∧ ∃ body a, extract p.source = some body ∧
      proposal.data.toList = encode [lower body] ∧ a.input = payload p body ∧
      load e = some a ∧ V3.productionAdmitted a := by
  obtain ⟨input, translated, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, same, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨cert, issued, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  obtain ⟨body, source, identity, _⟩ := elaborated translated
  obtain ⟨_, _, canonical, admitted⟩ := V3.issue_exact.mp issued
  refine ⟨rfl, body, ⟨input, some cert⟩, source, ?_, identity, ?_, admitted⟩
  · simp [guard, failure] at same
    simp [same, identity, payload]
  · obtain ⟨_, valid⟩ := admitted
    subst cert
    simp [load, translated, guard, V3.start_exact.mpr valid]

theorem load_exact (ok : load e = some a) :
    CompilesSuccessfully e.expected e ∧ V3.productionAdmitted a ∧
    ∃ body, extract e.expected.source = some body ∧ a.input = payload e.expected body ∧
      e.file = envelope e.expected (V3.certificate a.input ranks) ∧
      V3.start a = some (V3.straight [lower body]) := by
  obtain ⟨input, translated, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, same, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨k, opened, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  have admitted : V3.productionAdmitted ⟨input, some (V3.certificate input ranks)⟩ :=
    ⟨k, V3.start_exact.mp opened⟩
  obtain ⟨body, source, identity, ref⟩ := elaborated translated
  simp [guard, failure] at same
  refine ⟨?_, admitted, body, source, identity, same, ?_⟩
  · have issued := V3.issue_exact.mpr
      (show input.generation.size = 16 ∧ ranks.length = 15 ∧
        V3.certificate input ranks = V3.certificate input ranks ∧
        V3.productionAdmitted ⟨input, some (V3.certificate input ranks)⟩ from
        ⟨(V3.start_exact.mp opened).choose_spec.1, rfl, rfl, admitted⟩)
    exact ⟨input.image, by simp [compile, translated, guard, issued, ← same]⟩
  · have h : V3.Identity input k := (V3.start_safe opened).1
    have fmt : input.format = .compact := by rw [identity]; rfl
    rw [V3.Identity, fmt] at h
    obtain ⟨_, read, _, eq⟩ := h
    cases Option.some.inj (read.symm.trans ref)
    exact opened.trans (congrArg some eq)

theorem no_substitution {other : Executable} {b}
    (first : load e = some a) (second : load other = some b) (same : e.file = other.file) :
    e.expected = other.expected := by
  obtain ⟨_, _, _, _, left, x, k⟩ := load_exact first
  obtain ⟨_, _, _, _, right, y, j⟩ := load_exact second
  have eq := x.symm.trans (same.trans y)
  simp only [envelope, List.append_cancel_left_eq] at eq
  have gen := (V3.start_exact.mp k).choose_spec.1
  have gen' := (V3.start_exact.mp j).choose_spec.1
  rw [left] at gen
  rw [right] at gen'
  have pair := (V3.certificate_injective (r := ranks) (t := ranks)
    (p := ⟨.compact, e.expected.generation, e.expected.source, ⟨(V3.certificate a.input ranks).toArray⟩⟩)
    (q := ⟨.compact, other.expected.generation, other.expected.source, ⟨(V3.certificate b.input ranks).toArray⟩⟩)
    gen gen' rfl rfl eq).1
  simp at pair
  exact (show ∀ l r : OmegaProgram, l.generation = r.generation → l.source = r.source → l = r
    from fun l r => by cases l; cases r; simp; grind) _ _ pair.1 pair.2.1

#print axioms elaborated
#print axioms compile_exact
#print axioms load_exact
#print axioms no_substitution

end Omega.Synchronization.Compiler
