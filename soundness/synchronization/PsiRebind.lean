import PsiCertified

namespace Omega.Synchronization.Compiler.Rebind
open Hosted Hosted.Link Serial Mandatory

-- 253 is an unbound cohort slot. It is legal only outside the old live
-- set. A deferred component has fact 250 instead and is never admitted.
def dormantOnly (bs : List Body) (old fresh : Bindings) : Bool :=
  (sites bs).all fun k =>
    decide (old.lookup k = fresh.lookup k) || decide (old.lookup k = some (253, 0))

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {old fresh : Bindings} {capture nextCapture : Option Installation}
  {live nextLive : Nat → Bool} {env : Environment} {stack tail : List Nat}
  {s t : State}
  {c : CertifiedPsi q bs offers catalog old capture live}
  {d : CertifiedPsi q bs offers catalog fresh nextCapture nextLive}

-- Same bytes, root, raw bodies, provider offers and descriptor order.
-- No cached admission or previous live-set witness authorizes a change.
def refresh (_prior : CertifiedPsi q bs offers catalog old capture live)
    (bindings : Bindings) (actual : Option Installation) (active : Nat → Bool) :
    Option (CertifiedPsi q bs offers catalog bindings actual active) :=
  if dormantOnly bs old bindings then certify q bs offers catalog bindings actual active
  else none

theorem refresh_exact :
    (refresh c fresh nextCapture nextLive).map Subtype.val =
      if dormantOnly bs old fresh then launch q bs offers catalog fresh nextCapture nextLive
      else none := by
  unfold refresh
  split
  · exact certify_exact
  · rfl

theorem changed_bound {k : Nat} (used : k ∈ sites bs)
    (bound : old.lookup k ≠ some (253, 0)) (changed : old.lookup k ≠ fresh.lookup k) :
    refresh c fresh nextCapture nextLive = none := by
  unfold refresh
  split
  next ok =>
    have h := List.all_eq_true.mp ok k used
    simp [changed, bound] at h
  · rfl

-- Even a dormant component is refused by the existing serial policy.
theorem component_refused {p : Installation} {b : Body}
    (mem : b ∈ p.bodies) (component : (38, 250) ∈ b.rows) :
    refresh c fresh (some p) nextLive = none := by
  apply (Option.map_eq_none_iff (f := Subtype.val)).mp
  rw [refresh_exact]
  split
  · cases h : launch q bs offers catalog fresh (some p) nextLive with
    | none => rfl
    | some installed =>
      obtain ⟨same, _, replay⟩ := launch_iff.mp h
      cases Option.some.inj same
      exact False.elim (Gate.no_report (strict := true) (forced := true) (captured := true)
        (q := q) (bs := bs) (offers := offers) (catalog := catalog) (table := fresh)
        (live := nextLive) mem component rfl (by decide) (Gate.replay_iff.mp replay))
  · rfl

private theorem filter_eq {xs : List Row} {f g : Row → Option Nat}
    (same : ∀ r ∈ xs, f r = g r) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, same x (by simp),
      ih (fun r hr => same r (List.mem_cons_of_mem _ hr))]

-- No reachable frame can read a changed slot. Check every occurrence,
-- including duplicate keys. Binding may add call edges as well as rows.
theorem active_body (path : Run c env stack s) (ok : dormantOnly bs old fresh = true)
    {b : Body} (member : b ∈ c.val.bodies) (frame : b.id ∈ stack)
    (nextCert : CertifiedPsi q bs offers catalog fresh nextCapture nextLive) :
    b ∈ nextCert.val.bodies := by
  have ex := run_refines path
  have reached := (stack_refines policy_reviewed ex).1 _ frame
  have valid := Hosted.refines policy_reviewed (execution_admitted ex).2.2
  obtain ⟨_, _, _, _, _, left, _, _, _⟩ := deadlock_free c.property env
  obtain ⟨_, _, _, _, _, right, _, _, _⟩ := deadlock_free nextCert.property env
  have original := member
  rw [left] at member
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  have same : ∀ r ∈ a.rows, edge old r = edge fresh r ∧ origin old r = origin fresh r := by
    rintro ⟨tag, k⟩ row
    by_cases key : tag = 38
    · subst tag
      have used : k ∈ sites bs := List.mem_flatMap.mpr
        ⟨a, ha, List.mem_filterMap.mpr ⟨(38,k), row, rfl⟩⟩
      have allowed := List.all_eq_true.mp ok k used
      simp only [Bool.or_eq_true, decide_eq_true_eq] at allowed
      rcases allowed with eq | dormant
      · simp [edge, origin, eq]
      · have unknown : (38,253) ∈ (bind old a).rows :=
          List.mem_map.mpr ⟨(38,k), row, by simp [origin, dormant]⟩
        exact False.elim ((exclusion valid original unknown rfl).2 reached)
    · constructor
      · simp [edge, guard, key]; rfl
      · unfold origin
        simp only
        split <;> first | rfl | contradiction
  have edges := filter_eq (fun r hr => (same r hr).1)
  have rows : a.rows.map (fun r => (r.1, origin old r)) =
      a.rows.map (fun r => (r.1, origin fresh r)) :=
    List.map_congr_left (fun r hr => by rw [(same r hr).2])
  rw [right]
  apply List.mem_map.mpr
  exact ⟨a, ha, by simp only [Link.bind, edges, rows]⟩


-- Calls through the immutable descriptor list can point at a different
-- linked body. Its id and candidate bit must be preserved even when it
-- has not appeared on the stack yet.
private theorem candidate (prior : CertifiedPsi q bs offers catalog old capture live)
    (later : CertifiedPsi q bs offers catalog fresh nextCapture nextLive)
    (host : Environment) {b : Body} (member : b ∈ prior.val.bodies)
    (marked : b.candidate = true) :
    ∃ alt ∈ later.val.bodies, alt.id = b.id ∧ alt.candidate = true := by
  obtain ⟨_, _, _, _, _, left, _, _, _⟩ := deadlock_free prior.property host
  obtain ⟨_, _, _, _, _, right, _, _, _⟩ := deadlock_free later.property host
  rw [left] at member
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  rw [right]
  exact ⟨Link.bind fresh a, List.mem_map_of_mem ha, rfl, marked⟩

theorem transport_step (path : Run c env stack s)
    (ok : dormantOnly bs old fresh = true) (move : Step c env stack s tail t)
    (later : CertifiedPsi q bs offers catalog fresh nextCapture nextLive) :
    Step later env stack s tail t := by
  cases move with
  | call body edge => exact .call (active_body path ok body (by simp) later) edge
  | indirect body row target marked =>
    obtain ⟨alt, found, same, flag⟩ := candidate c later env target marked
    rw [← same]
    exact .indirect (active_body path ok body (by simp) later) row found flag
  | transfer body edge => exact .transfer (active_body path ok body (by simp) later) edge
  | leave => exact .leave
  | row body member effect => exact .row (active_body path ok body (by simp) later) member effect
  | pause => exact .pause
  | resume => exact .resume
  | poll allowed => exact .poll allowed

-- Existence of a matching execution is proved by induction. The checker
-- never requests or replays an observed trace.
theorem transport (path : Run c env stack s)
    (checked : refresh c fresh nextCapture nextLive = some d) : Run d env stack s := by
  have ok : dormantOnly bs old fresh = true := by
    unfold refresh at checked
    split at checked
    · assumption
    · contradiction
  induction path with
  | start =>
    obtain ⟨_, _, _, first, _⟩ := deadlock_free c.property env
    obtain ⟨_, _, _, last, _⟩ := deadlock_free d.property env
    rw [← first, last]
    exact .start
  | next before move ih => exact .next ih (transport_step before ok move d)

-- Only an outstanding external wait may change a binding. A sponsor
-- pause alone confers no authority. The next poll uses the same environment.
inductive History (q : Request) (bs : List Body) (offers : Offers) (catalog : List Nat)
    (env : Environment) :
    {table : Bindings} → {actual : Option Installation} → {active : Nat → Bool} →
    CertifiedPsi q bs offers catalog table actual active → List Nat → State → Prop where
  | start {table actual active} (cert : CertifiedPsi q bs offers catalog table actual active) :
      History q bs offers catalog env cert [cert.val.entry] .running
  | next {table actual active} {cert : CertifiedPsi q bs offers catalog table actual active}
      {a u b v} :
      History q bs offers catalog env cert a u → Step cert env a u b v →
      History q bs offers catalog env cert b v
  | refreshWait {table actual active links captured proposed}
      {prior : CertifiedPsi q bs offers catalog table actual active}
      {later : CertifiedPsi q bs offers catalog links captured proposed}
      {frames} :
      History q bs offers catalog env prior frames .outside →
      refresh prior links captured proposed = some later →
      History q bs offers catalog env later frames .outside

theorem history_refines (path : History q bs offers catalog env c stack s) :
    Run c env stack s := by
  induction path with
  | start => exact .start
  | next _ move ih => exact .next ih move
  | refreshWait _ checked ih => exact transport ih checked

theorem history_safe (path : History q bs offers catalog env c stack s) :
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
    catalog = c.val.descriptors ∧ c.val.bodies = bs.map (Link.bind old) ∧
    s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨_, actual, bytes, entry, descriptors, bodies, _, safe⟩ := run_safe (history_refines path)
  exact ⟨actual, bytes, entry, descriptors, bodies, safe⟩

-- A concrete dormant resolution can add an edge without changing the
-- descriptor on which a nested call is waiting. Byte 1 is model input,
-- not a claim about the wire decoder.
private def exampleRequest : Request := ⟨⟨#[1]⟩, 1⟩
private def exampleBodies : List Body :=
  [⟨1, [4], [(0,0)], false⟩, ⟨2, [], [(38,2)], false⟩,
   ⟨3, [], [(0,0)], false⟩, ⟨4, [], [(38,4)], false⟩]
private def previous : Bindings := [(2,253,0), (4,4,0)]
private def following : Bindings := [(2,2,3), (4,4,0)]
private def installed (links : Bindings) : Installation :=
  ⟨exampleRequest.bytes, 1, exampleBodies.map (Link.bind links), []⟩
private def activeIds (id : Nat) := id == 1 || id == 4
private def exampleHost : Environment :=
  ⟨fun state => state = .outside ∨ state = .running, by
    rintro state (rfl | rfl) <;> simp⟩

private def before : CertifiedPsi exampleRequest exampleBodies [(1,3)] []
    previous (some (installed previous)) activeIds := ⟨installed previous, rfl⟩
private def after : CertifiedPsi exampleRequest exampleBodies [(1,3)] []
    following (some (installed following)) activeIds := ⟨installed following, rfl⟩

example : History exampleRequest exampleBodies [(1,3)] [] exampleHost after [4,1] .running := by
  have start := History.start (env := exampleHost) before
  have call : Step before exampleHost [1] .running [4,1] .running :=
    .call (b := ⟨1, [4], [(0,0)], false⟩) (by decide) (by decide)
  have wait : Step before exampleHost [4,1] .running [4,1] .outside :=
    .row (b := ⟨4, [], [(38,4)], false⟩) (r := (38,4)) (by decide) (by decide) (.inl rfl)
  have change : refresh before following (some (installed following)) activeIds = some after := by
    rfl
  exact .next (.refreshWait (.next (.next start call) wait) change) (.poll (.inr rfl))

example : dormantOnly exampleBodies following previous = false := by decide


#print axioms refresh_exact
#print axioms changed_bound
#print axioms component_refused
#print axioms active_body
#print axioms transport_step
#print axioms transport
#print axioms history_refines
#print axioms history_safe
end Omega.Synchronization.Compiler.Rebind
