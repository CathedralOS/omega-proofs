import PsiConstructionSource
import PsiServiceBuild

namespace Omega.Synchronization.Compiler.Construction

-- A source checkout is separate from both the publication and the receiver.
-- Fix the reviewed application and its aliases independently of the package
-- key, which commits only to the project path and product name.
structure Project where
  build : ServiceBuild.Project
  files : List (String × ByteArray)

abbrev Stamp := String × Nat × Nat

def inventory : List Stamp :=
  [
    ("build.omg",1540,0xad88b111dd55cd49c6ca07c2488c0ed5ade53f0bb3c9074002439fa12a251af7),
    ("alpha_compiler.omg",134501,0x17a135af043f952345fa0a09e1cdb312af1df40d99dab083d2c689f179e18073),
    ("alpha_compiler_core.omg",213051,0x46c555c997a83b4086c6630196b56b66d71bbed37f07f081e5aa143947f07ec3),
    ("build_sources.omg",14584,0x8c54fbd299bcde954f8ced47c59877cd61124baef36eec779fb7ea56db369bbc),
    ("input.omg",2023,0x54585dcdec24b27220804adeb4dc815e184fcb472985ddeff6d14aa69dc51de1),
    ("input_reader.omg",21130,0x1e87509eaf3128aeaa4596c799528d6377aaf4be1febaa400852a79526b6a771),
    ("main.omg",5575,0xe92045c74ed476add0be68a7f6eceab933005f6bb3f1a37b6925479a71f72c0a)
  ]
def filenames := inventory.tail.map Prod.fst

def stamp (f : String × ByteArray) : Stamp :=
  let key := (SourceDigest.digest f.2).data.foldl (fun n b => 256 * n + b.toNat) 0
  (f.1, f.2.size, key)

def Project.stamps (p : Project) :=
  (("build.omg", p.build.source) :: p.files).map stamp

def sourceRows (files : List (String × ByteArray)) : Option (List WaitDecl) := do
  let rows ← files.mapM (fun (name,src) => extract name src)
  return rows.flatten

-- Only use this profile for the frozen Construction project. Source
-- recognition, file identity and Build selection are independent checks.
def reviewProject (p : Project) : Option (List WaitDecl) := do
  let b ← ServiceBuild.extract p.build.source
  guard (b.product = "omega_construction" ∧ b.entry = "entry_start" ∧
    b.services.Perm ServiceBuild.streams)
  guard (p.stamps = inventory)
  let ds ← sourceRows p.files
  guard (ds.length = 28 ∧ (ds.flatMap WaitDecl.calls).length = 55)
  return ds

variable {p : Project} {ds : List WaitDecl}

theorem reviewed (ok : reviewProject p = some ds) :
    (∃ plan, ServiceBuild.extract p.build.source = some plan ∧
      plan.product = "omega_construction" ∧ plan.entry = "entry_start" ∧
      plan.services.Perm ServiceBuild.streams) ∧ p.stamps = inventory ∧
    sourceRows p.files = some ds ∧ ds.length = 28 ∧ (ds.flatMap WaitDecl.calls).length = 55 := by
  unfold reviewProject at ok
  obtain ⟨b,found,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,sel,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,pins,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rows,read,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,count,done⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj done
  refine ⟨⟨b,found,?_⟩,?_,read,?_⟩
  · simpa [guard] using sel
  · simpa [guard] using pins
  · simpa [guard] using count

private theorem everyFile {files : List (String × ByteArray)} {parts : List (List WaitDecl)}
    (ok : files.mapM (m := Option) (fun (name,src) => extract name src) = some parts) :
    ∀ f ∈ files, ∃ rows ∈ parts, extract f.1 f.2 = some rows := by
  induction files generalizing parts with
  | nil => simp
  | cons f tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨rs,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨more,others,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    intro x mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨rs, List.mem_cons_self, first⟩
    obtain ⟨xs,member,read⟩ := ih others x h
    exact ⟨xs,List.mem_cons_of_mem _ member,read⟩

theorem covered_file (ok : reviewProject p = some ds) (f : String × ByteArray) (member : f ∈ p.files) :
    ∃ rows, extract f.1 f.2 = some rows ∧ ∀ r ∈ rows, r ∈ ds := by
  have extracted := (reviewed ok).2.2.1
  unfold sourceRows at extracted
  obtain ⟨chunks,all,joined⟩ := Option.bind_eq_some_iff.mp extracted
  obtain ⟨rs,part,read⟩ := everyFile all f member
  cases Option.some.inj joined
  exact ⟨rs,read,fun r hr => List.mem_flatten.mpr ⟨rs,part,hr⟩⟩

theorem changed {other : Project} (ok : reviewProject p = some ds)
    (different : other.stamps ≠ p.stamps) : reviewProject other = none := by
  cases result : reviewProject other with
  | none => rfl
  | some rows => exact (different ((reviewed result).2.1.trans (reviewed ok).2.1.symm)).elim

#print axioms reviewed
#print axioms covered_file
#print axioms changed
end Omega.Synchronization.Compiler.Construction
