import PsiSourceDigest

namespace Omega.Synchronization.Compiler.Manifest

open SourceDigest

/- Identity projection for published PSIART v4 with no optimization selections.
   The caller must still validate canonical PSITERM, publication declarations,
   evidence seals and debug records before admitting the artifact. -/
structure Identity where
  semantic : ByteArray
  manifest : ByteArray
  deriving DecidableEq

structure Sections where
  semantic : ByteArray
  optimization : ByteArray
  debug : Option ByteArray
  publication : ByteArray

private def le (width x : Nat) : ByteArray :=
  ⟨Array.ofFn (n := width) fun i => (x >>> (8 * i.val)).toUInt8⟩

private def field (bytes : ByteArray) (offset width : Nat) : Nat :=
  (bytes.extract offset (offset + width)).data.foldr (fun x n => x.toNat + 256 * n) 0

private def magic (s : String) : ByteArray := s.toUTF8.push 0
private def vocabulary := le 2 143
private def psiart := (magic "PSIART").push 0 ++ le 2 4
private def psiterm := magic "PSITERM" ++ le 2 325 ++ vocabulary

-- Variable-width section digests include a little-endian u64 byte length.
-- The execution identity uses three fixed-width fields without a length.
private def hash (domain : String) (bytes : ByteArray) : ByteArray :=
  digest (magic domain ++ le 8 bytes.size ++ bytes)

def semanticIdentity (semantic : ByteArray) : ByteArray :=
  vocabulary ++ hash "psi-terminal-semantic-fingerprint" semantic

private def emptySelections : ByteArray :=
  (magic "PSIOPT").push 0 ++ le 4 1 ++ le 4 0

def optimizationRecord (semantic : ByteArray) : ByteArray :=
  magic "PSIOEXE" ++ le 2 2 ++ le 8 emptySelections.size ++ emptySelections ++ semantic ++ semantic

def optimizationIdentity (semantic : ByteArray) : ByteArray :=
  let selections := hash "psi.optimization-selections.v1" emptySelections
  digest (magic "psi.preterminal-optimization-execution.v1" ++ selections ++ semantic ++ semantic)

def publishedIdentity (semantic : ByteArray) (debug : Option ByteArray) (publication : ByteArray) : ByteArray :=
  let debugField := match debug with
    | none => le 1 0
    | some d => le 1 1 ++ hash "psi-terminal-debug-section" d
  -- The portable artifact has no installation record.
  let base := hash "psi-terminal-artifact-manifest"
    (le 2 4 ++ semantic ++ optimizationIdentity semantic ++ le 1 0 ++ debugField)
  let pub := hash "psi-publication-section" publication
  hash "psi-published-artifact" (base ++ pub)

def Sections.encode (s : Sections) : ByteArray :=
  let debugField := match s.debug with
    | none => le 1 0
    | some d => le 1 1 ++ le 8 d.size
  psiart ++ le 8 s.semantic.size ++ le 8 s.optimization.size ++ debugField ++ le 8 s.publication.size ++
    s.semantic ++ s.optimization ++ s.debug.getD .empty ++ s.publication

-- Use Nat for offsets. Check the complete extent before taking any variable
-- length slices. The accepted envelope must also round-trip byte for byte.
def sections? (bytes : ByteArray) : Option Sections := do
  guard (35 ≤ bytes.size ∧ bytes.size < 2 ^ 64 ∧ bytes.extract 0 10 = psiart)
  let tag ← bytes[26]?
  guard (tag = 0 ∨ tag = 1)
  let start := if tag = 1 then 43 else 35
  let body := field bytes 10 8
  let opts := field bytes 18 8
  let dbg := if tag = 1 then field bytes 27 8 else 0
  let pub := field bytes (start - 8) 8
  let a := start + body
  let b := a + opts
  let c := b + dbg
  guard (12 < body ∧ opts = 102 ∧ 8 < pub ∧ c + pub = bytes.size)
  return ⟨bytes.extract start a, bytes.extract a b,
    if tag = 1 then some (bytes.extract b c) else none, bytes.extract c bytes.size⟩

def debugMatches (semantic : ByteArray) : Option ByteArray → Bool
  | none => true
  | some d => d.size ≥ 52 && d.extract 0 44 == (magic "PSIDBG").push 0 ++ le 2 1 ++ semantic

def publicationMatches (semantic pub : ByteArray) : Bool :=
  let metadata := field pub 0 8
  let pos := 8 + metadata
  metadata > 0 && pos ≤ pub.size &&
    (pos == pub.size ||
      (pos + 48 ≤ pub.size &&
       pub.extract pos (pos + 44) == magic "PSIOEVD" ++ le 2 1 ++ semantic &&
       let count := field pub (pos + 44) 4
       let remaining := pub.size - (pos + 48)
       48 * count ≤ remaining && (count == 0) == (remaining == 0)))

def Supported (s : Sections) (semantic : ByteArray) : Prop :=
  s.semantic.extract 0 12 = psiterm ∧ s.optimization = optimizationRecord semantic ∧
  debugMatches semantic s.debug = true ∧ publicationMatches semantic s.publication = true

instance (s semantic) : Decidable (Supported s semantic) := by unfold Supported; infer_instance

def read? (bytes : ByteArray) : Option Identity := do
  let s ← sections? bytes
  let semantic := semanticIdentity s.semantic
  guard (bytes = s.encode ∧ Supported s semantic)
  return ⟨semantic, publishedIdentity semantic s.debug s.publication⟩

variable {bytes : ByteArray} {id : Identity}

-- Both optimization endpoints must equal the independently recomputed
-- semantic identity. The entire debug and publication slices enter the hash.
theorem exact (ok : read? bytes = some id) :
    ∃ s, sections? bytes = some s ∧ bytes = s.encode ∧ Supported s id.semantic ∧
      id.semantic = semanticIdentity s.semantic ∧
      id.manifest = publishedIdentity id.semantic s.debug s.publication := by
  obtain ⟨s, parsed, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, valid, out⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj out
  have h : bytes = s.encode ∧ Supported s (semanticIdentity s.semantic) := by
    simpa [guard, failure] using valid
  exact ⟨s, parsed, h.1, h.2, rfl, rfl⟩

theorem lengths (ok : read? bytes = some id) :
    id.semantic.size = 34 ∧ id.manifest.size = 32 := by
  obtain ⟨_, _, _, _, sem, pub⟩ := exact ok
  rw [pub, sem]
  have size : vocabulary.size = 2 := by simp [vocabulary, le, ByteArray.size]
  simp only [semanticIdentity, publishedIdentity, hash, ByteArray.size_append, digest_size, size]
  constructor <;> trivial

theorem malformed :
    read? bytes = none ↔ ∀ s, sections? bytes = some s →
      ¬ (bytes = s.encode ∧ Supported s (semanticIdentity s.semantic)) := by
  constructor
  · intro denied s parsed valid
    unfold read? at denied
    rw [parsed] at denied
    simp [guard, valid] at denied
  · intro denied
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro _ ok
    obtain ⟨s, parsed, eq, support, sem, _⟩ := exact ok
    exact denied s parsed ⟨eq, sem ▸ support⟩

#print axioms exact
#print axioms lengths
#print axioms malformed

end Omega.Synchronization.Compiler.Manifest
