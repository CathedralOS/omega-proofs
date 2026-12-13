import PsiScopes

namespace Omega.Synchronization.Psi.Scopes

-- A handler must acquire the declared resource in its first step.
private def handler (x : Nat) : Expr → Bool
  | .acquire y _ | .scope y _ _ => x == y
  | .times 0 _ k => handler x k
  | _ => false

private theorem handle_exact (x : Nat) (e : Expr) :
    Nested.handlerFor x (expand e) = handler x e := by
  induction e <;> try rfl
  case times n a b _ ih =>
    cases n with
    | zero => exact ih
    | succ => rfl

-- Independent source rules. An implicit acquisition must descend from all
-- current holds. At body entry these are outer holds, so a nested release
-- cannot consume the scope lock or a caller's lock. At the continuation,
-- the implicit hold is gone. Repetitions check the body once for any
-- positive count, without using publications from earlier iterations.
def verify (rank : Nat → Nat) (outer held sent : List Nat) : Expr → Bool
  | .ret => held.isEmpty
  | .acquire x k =>
    (held ++ outer).all (fun prior => decide (rank x < rank prior)) &&
      verify rank outer (x :: held) sent k
  | .release x k =>
    held.contains x && verify rank outer (held.erase x) sent k
  | .publish x k => verify rank outer held (x :: sent) k
  | .wait x k => sent.contains x && verify rank outer held sent k
  | .callback _ a b =>
    verify rank (held ++ outer) [] sent a && verify rank outer held sent b
  | .irq x a b =>
    handler x a && verify rank (held ++ outer) [] sent a && verify rank outer held sent b
  | .attempt x a b =>
    !(held ++ outer).contains x && verify rank outer (x :: held) sent a &&
      verify rank outer held sent b
  | .scope x a b =>
    (held ++ outer).all (fun prior => decide (rank x < rank prior)) &&
      verify rank (x :: (held ++ outer)) [] sent a && verify rank outer held sent b
  | .times 0 _ b => verify rank outer held sent b
  | .times (_+1) a b =>
    verify rank (held ++ outer) [] sent a && verify rank outer held sent b

private theorem copies_exact (r : Nat → Nat) (outer held sent : List Nat)
    (a b : Nested.Code) (n : Nat) :
    Nested.verify r outer held sent (copies a b (n+1)) =
      (Nested.verify r (held ++ outer) [] sent a && Nested.verify r outer held sent b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, Nested.verify, ih, ← Bool.and_assoc, Bool.and_self]

theorem verify_exact (r : Nat → Nat) (outer held sent : List Nat) (e : Expr) :
    Nested.verify r outer held sent (expand e) = verify r outer held sent e := by
  induction e generalizing outer held sent with
  | times n a b ia ib =>
    cases n with
    | zero => exact ib outer held sent
    | succ n => simp only [verify, expand, copies_exact, ia, ib]
  | _ => simp [verify, expand, Nested.verify, handle_exact, Bool.and_assoc, *]

theorem check_exact (r : Nat → Nat) (es : List Expr) :
    Nested.check r (Nested.program (es.map expand)) = true ↔
      ∀ e ∈ es, verify r [] [] [] e = true := by
  rw [Nested.check, List.all_eq_true]
  constructor
  · intro accepted e mem
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp (List.mem_map_of_mem (f := expand) mem)
    have atWorker := accepted i (List.mem_finRange i)
    rw [Nested.program, eq, verify_exact] at atWorker
    exact atWorker
  · intro accepted i _
    have elem := List.get_mem (es.map expand) i
    obtain ⟨e, mem, eq⟩ := List.mem_map.mp elem
    rw [Nested.program, ← eq, verify_exact]
    exact accepted e mem

theorem source_checked {a : V3.ProductionArtifact} {source : ByteArray} {k : V3.Kernel}
    (expanded : lower source = some a.input.source) (fmt : a.input.format = .nested)
    (checked : V3.start a = some k) :
    ∃ es ranks, parse source = some es ∧
      a.evidence = some (V3.certificate a.input ranks) ∧
      (∀ e ∈ es, verify (rank ranks) [] [] [] e = true) := by
  obtain ⟨es, parsed, _, rfl, _⟩ := admission expanded fmt checked
  obtain ⟨ranks, _, _, eq, loaded⟩ := V3.start_exact.mp checked
  have valid := (V3.loaded_exact loaded).2
  rw [V3.trees] at valid
  change Nested.check _ (Nested.program (es.map expand)) = true at valid
  exact ⟨es, ranks, parsed, eq, (check_exact _ es).mp valid⟩

-- The statements describe two distinct transitions. Availability, delivery
-- and notification inputs may all change in between. No atomic region is
-- introduced by expanding a scope.
variable (locks sent : List Nat) (stack : List Nested.Frame)
variable (avail ready avail' ready' : Nat → Bool) (d d' : Bool)

theorem scope_entry (x : Nat) (a b : Expr) :
    let t : Nested.Thread := ⟨locks, sent, expand (.scope x a b), stack⟩
    let frame : Nested.Frame := ⟨.callback x, x :: locks, .release x (expand b)⟩
    let child : Nested.Thread := ⟨[], sent, expand a, frame :: stack⟩
    (Nested.step t avail ready d = none ↔ avail x = false) ∧
    (avail x = true → ∃ u, Nested.step t avail ready d = some u ∧
      Nested.step u avail' ready' d' = some child ∧
      Nested.owned child = x :: Nested.owned t) := by
  simp [expand, Nested.step, Nested.enter, Nested.owned, Nested.suspended]
  exact fun granted => ⟨_, ⟨granted, rfl⟩, rfl⟩

-- No return discards a local lock. Even if the body publishes new signals,
-- the restored frame releases precisely the acquisition preceding entry.
theorem scope_exit (x : Nat) (b : Expr) (localLocks : List Nat) :
    let frame : Nested.Frame := ⟨.callback x, x :: locks, .release x (expand b)⟩
    let child : Nested.Thread := ⟨localLocks, sent, .ret, frame :: stack⟩
    (∃ u, Nested.step child avail ready d = some u ∧
      Nested.step u avail' ready' d' = some ⟨locks, sent, expand b, stack⟩) ↔
      localLocks = [] := by
  simp [Nested.step]
  exact ⟨fun ⟨_, ⟨empty, _⟩, _⟩ => empty, fun empty => ⟨_, ⟨empty, rfl⟩, by simp⟩⟩

theorem repeat_entry (n : Nat) (a b : Expr) :
    let t : Nested.Thread := ⟨locks, sent, expand (.times (n+1) a b), stack⟩
    let frame : Nested.Frame := ⟨.callback 1, locks, expand (.times n a b)⟩
    Nested.step t avail ready d = some ⟨[], sent, expand a, frame :: stack⟩ := by
  rfl

theorem repeat_return (n : Nat) (a b : Expr) :
    let frame : Nested.Frame := ⟨.callback 1, locks, expand (.times n a b)⟩
    Nested.step ⟨[], sent, .ret, frame :: stack⟩ avail ready d =
      some ⟨locks, sent, expand (.times n a b), stack⟩ ∧
      expand (.times 0 a b) = expand b := by
  exact ⟨rfl, rfl⟩

#print axioms verify_exact
#print axioms check_exact
#print axioms source_checked
#print axioms scope_entry
#print axioms scope_exit
#print axioms repeat_entry
#print axioms repeat_return
end Omega.Synchronization.Psi.Scopes
