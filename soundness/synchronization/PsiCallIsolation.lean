import PsiControl

namespace Omega.Synchronization.Compiler.CallIsolation
open Hosted Hosted.Link Serial Cursor

abbrev Graph := List (Nat × List Nat)
def code (g : Graph) : Cursor.Code :=
  g.map fun (id, calls) => ⟨id,1,[⟨1,calls.map Action.call ++ [.retUnit]⟩]⟩

-- Compare the same first-match lookup as Cursor.fetch and Cursor.enter.
-- Unrelated machines may appear anywhere in the installation.
def check (g : Graph) (entry : Nat) (installed : Cursor.Code) : Bool :=
  let ids := g.map Prod.fst
  decide (entry ∈ ids ∧ ids.Nodup) &&
    g.all (fun row => row.2.all ids.contains) &&
    ids.all (fun id => decide (installed.find? (·.id == id) = (code g).find? (·.id == id)))

variable {g : Graph} {installed : Cursor.Code} {entry : Nat} {s : Config}

private theorem checked (ok : check g entry installed = true) :
    entry ∈ g.map Prod.fst ∧
    (∀ row ∈ g, ∀ target ∈ row.2, target ∈ g.map Prod.fst) ∧
    ∀ id ∈ g.map Prod.fst, installed.find? (·.id == id) = (code g).find? (·.id == id) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at ok
  exact ⟨ok.1.1.1, ok.1.2, ok.2⟩

private theorem sameFetch (ok : check g entry installed = true) {pc : PC}
    (here : pc.machine ∈ g.map Prod.fst) :
    fetch installed pc = fetch (code g) pc := by
  unfold fetch
  rw [(checked ok).2.2 _ here]

private theorem sameEntry (ok : check g entry installed = true) {id : Nat}
    (here : id ∈ g.map Prod.fst) :
    enter installed id = enter (code g) id := by
  unfold enter
  rw [(checked ok).2.2 _ here]

private theorem shape (ok : check g entry installed = true) {pc : PC} {a : Action}
    (found : fetch (code g) pc = some a) :
    a = .retUnit ∨ ∃ t ∈ g.map Prod.fst, a = .call t := by
  simp only [fetch, Bind.bind, Option.bind_eq_some_iff] at found
  obtain ⟨owner, machine, block, within, site⟩ := found
  obtain ⟨⟨id, targets⟩, mem, rfl⟩ :=
    List.mem_map.mp (List.mem_of_find?_eq_some machine)
  have onlyBlock := List.mem_of_find?_eq_some within
  simp only [List.mem_singleton] at onlyBlock
  subst block
  have op := List.mem_of_getElem? site
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at op
  rcases op with ⟨t, edge, rfl⟩ | ret
  · exact .inr ⟨t, (checked ok).2.1 _ mem _ edge, rfl⟩
  · exact .inl ret

private def Inside (g : Graph) (s : Config) :=
  s.pc.machine ∈ g.map Prod.fst ∧ (∀ pc ∈ s.saved, pc.machine ∈ g.map Prod.fst) ∧
    (s.mode = .running ∨ s.mode = .paused)

private theorem pop (h : Inside g s) : Inside g (leave s) := by
  unfold leave
  split
  · exact ⟨h.1, h.2⟩
  next caller rest he =>
    have all := h.2.1
    rw [he, List.forall_mem_cons] at all
    exact ⟨all.1, all.2, h.2.2⟩

private theorem move (ok : check g entry installed = true) (h : Inside g s) (u : Choice) :
    Inside g (step installed u s) ∧ step installed u s = step (code g) u s := by
  unfold step
  rw [sameFetch ok h.1]
  split
  · exact ⟨h, rfl⟩
  rcases h.2.2 with run | paused
  · simp only [run]
    split
    · exact ⟨⟨h.1, h.2.1, .inr rfl⟩, rfl⟩
    split
    · exact ⟨⟨h.1, h.2.1, .inl rfl⟩, rfl⟩
    next a found =>
      split
      · exact ⟨⟨h.1, h.2.1, .inl rfl⟩, rfl⟩
      rcases shape ok found with rfl | ⟨t, target, rfl⟩
      · exact ⟨pop h, rfl⟩
      · simp only [Cursor.dispatch, call, sameEntry ok target]
        exact ⟨⟨target, List.forall_mem_cons.mpr ⟨h.1,h.2.1⟩, h.2.2⟩, trivial⟩
  · simp only [paused]
    refine ⟨?_, trivial⟩
    split
    · exact ⟨h.1, h.2.1, .inl rfl⟩
    · exact h

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {env : Environment}

-- The restricted execution shares the installed scheduler contract. It
-- does not claim the graph has the entire installed roster.
inductive Run (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (env : Environment) (g : Graph) : Config → Prop where
  | start : Run c env g (initial (code g) c.val.entry)
  | next {s : Config} {u : Choice} : Run c env g s → Permitted env c.val.bodies s u →
      Run c env g (step (code g) u s)

private theorem inside (ok : check g c.val.entry installed = true)
    (path : Reach c env installed s) : Inside g s := by
  induction path with
  | start _ => exact ⟨(checked ok).1, by simp [initial], .inl rfl⟩
  | next _ _ ih => exact (move ok ih _).1

-- Compare the current instruction and every saved return location,
-- including calls suspended recursively at the same instruction.
theorem invariant (ok : check g c.val.entry installed = true)
    (path : Reach c env installed s) :
    s.pc.machine ∈ g.map Prod.fst ∧ fetch installed s.pc = fetch (code g) s.pc ∧
    (∀ pc ∈ s.saved, pc.machine ∈ g.map Prod.fst ∧ fetch installed pc = fetch (code g) pc) ∧
    (s.mode = .running ∨ s.mode = .paused) ∧
    (∀ u, step installed u s = step (code g) u s) ∧ Valid (code g) s := by
  have h := inside ok path
  have valid := (run_refines path).2.1
  refine ⟨h.1, sameFetch ok h.1, fun pc mem =>
    ⟨h.2.1 pc mem, sameFetch ok (h.2.1 pc mem)⟩, h.2.2, fun u => (move ok h u).2,
    ?_, ?_, valid.2.2⟩
  · unfold ready
    rw [← sameFetch ok h.1]
    exact valid.1
  · intro pc mem
    unfold ready
    rw [← sameFetch ok (h.2.1 pc mem)]
    exact valid.2.1 pc mem

-- Admission is required for the full installation, even in the reverse
-- direction. The graph cannot grant authority to an unchecked image.
theorem reach_iff (ok : check g c.val.entry installed = true) :
    Reach c env installed s ↔ admit c.val.bodies installed = true ∧ Run c env g s := by
  have startSame : initial installed c.val.entry = initial (code g) c.val.entry := by
    unfold initial
    rw [sameEntry ok (checked ok).1]
  constructor
  · intro path
    refine ⟨(run_refines path).1, ?_⟩
    induction path with
    | start _ => rw [startSame]; exact .start
    | next prev allowed ih =>
      rw [(move ok (inside ok prev) _).2]
      exact .next ih allowed
  · rintro ⟨admitted, path⟩
    induction path with
    | start => rw [← startSame]; exact .start admitted
    | next _ allowed ih =>
      rw [← (move ok (inside ok ih) _).2]
      exact .next ih allowed

example : check [(2,[3,2]),(3,[2])] 2 (code [(9,[]),(3,[2]),(2,[3,2])]) = true := by decide
example : check [(2,[3])] 2 (code [(3,[]),(2,[3])]) = false := by decide
example : check [(2,[2])] 2 (code [(2,[]),(2,[2])]) = false := by decide
example : check [(2,[]),(2,[])] 2 (code [(2,[])]) = false := by decide
example : check [(2,[])] 9 (code [(2,[]),(9,[])]) = false := by decide

#print axioms invariant
#print axioms reach_iff

end Omega.Synchronization.Compiler.CallIsolation
