import PsiGuardSource

namespace Omega.Synchronization.Psi.GuardInventory

abbrev Source := String × String
abbrev Key := String × String
abbrev Tokens := List String

def startup := "instructions/execution/startup.omg"
def loopFile := "instructions/execution/execution.omg"
def wire := "psi_wire.omg"
def codec := "psi_wire_codec.omg"
def progress := "psi_wire_progress.omg"
def syncWire := "psi_wire_sync.omg"
def exec := "psi_wire_exec.omg"
def evalFile := "psi_wire_eval.omg"
def host := "psi_host.omg"

private def names (file : String) (ids : List String) : List Key := ids.map (file, ·)

def dispatch : List Key :=
  names startup ["start_with_program"] ++
  names loopFile ["resume", "resume_until"] ++
  names wire ["run_psi_module", "psi_act_step", "run_psi_module_with_env",
    "run_psi_build_module", "psi_exec_step_or_host", "psi_exec_until_host",
    "psi_exec_step_for_build", "psi_exec_init_host", "psi_host_read_arg", "psi_host_write_ret"] ++
  names evalFile ["exec_build_host_call", "psi_host_read_arg", "psi_host_write_ret"] ++
  names exec ["eval_simple_op"] ++
  names host ["complete_native_provider_result", "pending_native_provider_signature",
    "read_native_provider_argument", "retain_native_provider_argument", "psi_run_module_with_host",
    "psi_resume_native_provider_with_host", "psi_resume_after_output",
    "psi_resume_after_line", "psi_resume_after_byte", "psi_host_run_batch_inputs"]

def other : List Key :=
  names wire ["publication_error", "prepare_execution", "encode_psi_module", "decode_psi_module", "encode_psi_with_summary",
    "load_psi_interface_summary", "append_checked_ir_to_psi", "psi_env_supports_module",
    "reset_psi_module"] ++
  names codec ["reset_psi_module", "progress_entry_matches", "find_machine_slot",
    "find_block_slot", "measure_frame", "is_boundary_stub_m", "type_byte_size_m",
    "lookup_big_place_size", "psi_env_supports_module"] ++
  names evalFile ["append_checked_ir_to_psi", "encode_blk_row", "decode_op_row",
    "reserve_frame", "copy_call_params"] ++
  names exec ["decode_blk_row"] ++
  names progress ["live_layout", "ordinary_execution", "observations_bounded"] ++
  names syncWire ["vocabulary", "closed", "supported", "admission_request"] ++
  names "execution_layouts.omg" ["declaration_sizes", "boundary_stub", "place_size", "resolve"] ++
  names "psi_wire_parity_test.omg" ["reset_clean"]

def leaf : Key := (exec, "eval_simple_inner")
def hostLoop : Key := (host, "run_host_steps")

abbrev Edge := Key × Key

def direct : List Edge := [
  ((exec, "eval_simple_op"), leaf),
  ((loopFile, "resume_until"), leaf),
  ((host, "psi_run_module_with_host"), hostLoop),
  ((host, "psi_resume_native_provider_with_host"), hostLoop),
  ((host, "psi_resume_after_output"), hostLoop),
  ((host, "psi_resume_after_line"), hostLoop),
  ((host, "psi_resume_after_byte"), hostLoop),
  (hostLoop, hostLoop), (hostLoop, hostLoop)]

structure Report where
  exports : List Key := []
  helpers : List Key := []
  calls : List Edge := []
  deriving Repr

-- Only three identifier spellings can affect the inventory. A source
-- containing none of their substrings cannot contribute a declaration
-- or reference in this grammar. Matching is case sensitive.
private def relevant (s : String) :=
  s.contains "PsiModule" || s.contains leaf.2 || s.contains hostLoop.2

-- Preserve token boundaries across comments and quoted strings. Reject
-- nested block comments and multiline or unterminated strings.
private inductive State where
  | normal | slash | line | block | star | blockSlash | quoted | escape
  deriving DecidableEq

def tokenize (s : String) : Option Tokens := do
  let mut state := State.normal
  let mut word := ""
  let mut rev := []
  for c in s.toList do
    if state == .line then
      if c == '\n' || c == '\r' then state := .normal
      continue
    if state == .quoted || state == .escape then
      guard (c != '\n' && c != '\r')
      if state == .escape then state := .quoted
      else if c == '\\' then state := .escape
      else if c == '"' then state := .normal
      continue
    if state == .block || state == .star || state == .blockSlash then
      guard (!(state == .blockSlash && c == '*'))
      state := if state == .star && c == '/' then .normal
        else if c == '*' then .star else if c == '/' then .blockSlash else .block
      continue
    if state == .slash then
      if c == '/' then
        state := .line
        continue
      if c == '*' then
        state := .block
        continue
      rev := "/" :: rev
      state := .normal
    if c.isAlphanum || c == '_' then
      word := word.push c
    else
      if !word.isEmpty then
        rev := word :: rev
        word := ""
      if c == '/' then state := .slash
      else if c == '"' then
        rev := "\"\"" :: rev
        state := .quoted
      else if !(c == ' ' || c == '\t' || c == '\n' || c == '\r') then
        guard ("!&()*+,-.:;<=>@[]{}|~$%^?".toList.contains c)
        rev := String.singleton c :: rev
  guard (state == .normal || state == .line)
  if !word.isEmpty then rev := word :: rev
  return rev.reverse

-- Every relevant token belongs to one complete top-level declaration,
-- including nested helpers. A use path may contain a braced package name.
private def split (tokens : Tokens) : Option (List Tokens) := do
  let mut rows := []
  let mut row := []
  let mut stack := []
  let mut isUse := false
  for t in tokens do
    if row.isEmpty then isUse := t == "use"
    row := t :: row
    match t with
    | "(" => stack := ")" :: stack
    | "{" => stack := "}" :: stack
    | "[" => stack := "]" :: stack
    | ")" | "}" | "]" =>
      guard (stack.head? == some t)
      stack := stack.drop 1
    | _ => pure ()
    if stack.isEmpty && (t == ";" || (!isUse && t == "}")) then
      rows := row.reverse :: rows
      row := []
  guard (stack.isEmpty && row.isEmpty)
  return rows.reverse

-- An explicit alias must occur once and point to the correct file.
private def bindings (path : String) (rows : List Tokens) : Option Unit := do
  let imports := rows.filter (fun ts => ts.head? == some "use")
  let mut deps := []
  if path == wire then
    for file in [startup, loopFile] do
      guard (imports.count (← tokenize ("use " ++ file ++ ";")) == 1)
  if [wire, evalFile, host, exec, loopFile].contains path then deps := (codec, "pw_cod") :: deps
  if [wire, evalFile, host, exec, loopFile, startup].contains path then
    deps := (progress, "progress") :: deps
  if [wire, loopFile].contains path then deps := (exec, "pw_exe") :: deps
  if [wire, exec, loopFile].contains path then deps := (evalFile, "pw_evl") :: deps
  if [progress, wire].contains path then deps := (syncWire, "sync_wire") :: deps
  if [progress, syncWire, startup].contains path then deps := (codec, "wire") :: deps
  if path == startup then deps := (evalFile, "frames") :: deps
  if path == host then guard (imports.count (← tokenize "use psi_wire.omg;") == 1)
  for (file, name) in deps do
    let wanted ← tokenize ("use " ++ file ++ " as " ++ name ++ ";")
    guard (imports.filter (fun ts => ["as", name, ";"].isSuffixOf ts) == [wanted])

private def hits (needle : Tokens) (tokens : Tokens) : Nat := Id.run do
  let mut suffix := tokens
  let mut n := 0
  for _ in tokens do
    if needle.isPrefixOf suffix then n := n + 1
    suffix := suffix.drop 1
  return n

-- Count every occurrence of either name, even if used as a value or
-- hidden under a new qualification. Each must be a reviewed call form.
private def forms (caller : Key) : List String :=
  if caller == (exec, "eval_simple_op") then
    ["_ -> eval_simple_inner(m, st, f, oidx)"]
  else if caller == (loopFile, "resume_until") then
    ["transition |pw_exe|::eval_simple_inner(m, st, f, oidx) {"]
  else if caller == (host, "psi_run_module_with_host") then
    ["true -> run_host_steps(m, ram_slot, 0, cfg.budget, st, mem, env)"]
  else if caller == (host, "psi_resume_native_provider_with_host") then
    ["true -> run_host_steps(module, previous.entry_ram_slot, answered_calls, remaining_steps, state, memory, environment)"]
  else if caller == (host, "psi_resume_after_output") || caller == (host, "psi_resume_after_line") ||
      caller == (host, "psi_resume_after_byte") then
    ["; run_host_steps(module, previous.entry_ram_slot, previous.host_calls, remaining, state, memory, environment)"]
  else if caller == hostLoop then
    ["_ -> run_host_steps(m, ram_slot, host_calls, remaining_steps - 1, st, mem, env)",
     "_ -> run_host_steps(m, ram_slot, next_hc, remaining_steps - 1, st, mem, env)"]
  else []

private def record (report : Report) (path : String) (row : Tokens) : Option Report := do
  let exposed := row.head? == some "public"
  let rest := if exposed then row.drop 1 else row
  let kind :: name :: tokens := rest | failure
  guard (["machine", "const", "data", "trait", "use"].contains kind)
  -- Reject nested public declarations, unsupported visibility modifiers
  -- and references to the helpers outside of machine bodies.
  guard (!rest.contains "public")
  if kind != "machine" then
    guard (!row.contains leaf.2 && !row.contains hostLoop.2)
    return report
  let (sig, body) := tokens.span (· != "{")
  guard (!body.isEmpty && (sig.head? == some "(" || sig.head? == some "<"))
  guard (!sig.contains leaf.2 && !sig.contains hostLoop.2)
  let key := (path, name)
  let mut out := report
  if exposed && sig.contains "PsiModule" then
    out := { out with exports := key :: out.exports }
  if name == leaf.2 || name == hostLoop.2 then
    guard (!exposed && sig.contains "PsiModule")
    out := { out with helpers := key :: out.helpers }
  let n := body.count leaf.2
  let k := body.count hostLoop.2
  let allowed := forms key
  guard (n + k == allowed.length)
  for shape in allowed do
    guard (hits (← tokenize shape) body == 1)
  return { out with calls := List.replicate n (key, leaf) ++ List.replicate k (key, hostLoop) ++ out.calls }

def inspect (file : Source) : Option Report := do
  let (path, src) := file
  if !relevant src then return {}
  let rows ← split (← tokenize src)
  bindings path rows
  let mut out : Report := {}
  for row in rows do
    out ← record out path row
  return out

def merge (reports : List Report) : Report :=
  ⟨reports.flatMap Report.exports, reports.flatMap Report.helpers, reports.flatMap Report.calls⟩

def project (files : List Source) : Option Report := do
  guard ((files.map Prod.fst).Nodup)
  return merge (← files.mapM inspect)

def Closed (r : Report) : Prop :=
  r.exports.Perm (dispatch ++ other) ∧ r.helpers.Perm [leaf, hostLoop] ∧ r.calls.Perm direct

instance (r : Report) : Decidable (Closed r) := by
  unfold Closed
  infer_instance

def accept (files : List Source) : Option Report := do
  let report ← project files
  if Closed report then some report else none

variable {files : List Source} {r : Report}

theorem accept_exact :
    accept files = some r ↔ project files = some r ∧ Closed r := by
  cases h : project files with
  | none => simp [accept, h]
  | some q =>
    by_cases ok : Closed q
    · simp [accept, h, ok]; grind
    · simp [accept, h, ok]; grind

private theorem covered {reports : List Report} {f : Source}
    (ok : files.mapM inspect = some reports) (listed : f ∈ files) :
    ∃ q ∈ reports, inspect f = some q := by
  induction files generalizing reports with
  | nil => contradiction
  | cons a rest ih =>
    rw [List.mapM_cons] at ok
    cases head : inspect a with
    | none => simp [head] at ok
    | some q =>
      cases tail : rest.mapM inspect with
      | none => simp [head, tail] at ok
      | some qs =>
        simp [head, tail] at ok
        subst reports
        rcases List.mem_cons.mp listed with same | member
        · exact ⟨q, List.mem_cons_self, same.symm ▸ head⟩
        obtain ⟨b, mem, found⟩ := ih tail member
        exact ⟨b, List.mem_cons_of_mem q mem, found⟩

-- No silently skipped reports. Every supplied file has been inspected,
-- and its exports, definitions and calls occur in the combined inventory.
theorem file_covered (ok : accept files = some r) {f : Source} (member : f ∈ files) :
    ∃ q, inspect f = some q ∧ q.exports ⊆ r.exports ∧
      q.helpers ⊆ r.helpers ∧ q.calls ⊆ r.calls := by
  have h := (accept_exact.mp ok).1
  cases allRows : files.mapM inspect with
  | none => simp [project, allRows] at h
  | some reports =>
    simp [project, allRows] at h
    obtain ⟨q, mem, found⟩ := covered allRows member
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp h
    have eq : merge reports = r := Option.some.inj same
    subst r
    exact ⟨q, found, fun _ use => List.mem_flatMap.mpr ⟨q, mem, use⟩,
      fun _ use => List.mem_flatMap.mpr ⟨q, mem, use⟩,
      fun _ use => List.mem_flatMap.mpr ⟨q, mem, use⟩⟩

theorem public_exact (ok : accept files = some r) (key : Key) :
    key ∈ r.exports ↔ key ∈ dispatch ∨ key ∈ other := by
  rw [(accept_exact.mp ok).2.1.mem_iff, List.mem_append]

theorem call_counts (ok : accept files = some r) (e : Edge) :
    r.calls.count e = direct.count e :=
  (accept_exact.mp ok).2.2.2.count_eq e

-- Paths here use only the two restricted targets. A path is nonempty.
-- Unrestricted helper-to-helper calls elsewhere are not edges of this graph.
inductive Path (r : Report) : Key → Key → Prop where
  | single {x y} : (x,y) ∈ r.calls → Path r x y
  | next {x y z} : Path r x y → (y,z) ∈ r.calls → Path r x z

private theorem caller (ok : accept files = some r) {x y : Key} (e : (x,y) ∈ r.calls) :
    (x ∈ dispatch ∨ x = hostLoop) ∧ (y = leaf ∨ y = hostLoop) := by
  have mem := (accept_exact.mp ok).2.2.2.mem_iff.mp e
  have closed : ∀ edge ∈ direct,
      (edge.1 ∈ dispatch ∨ edge.1 = hostLoop) ∧ (edge.2 = leaf ∨ edge.2 = hostLoop) := by
    decide
  exact closed _ mem

theorem restricted_path (ok : accept files = some r) {x y : Key} (path : Path r x y) :
    (x ∈ dispatch ∨ x = hostLoop) ∧ (y = leaf ∨ y = hostLoop) := by
  induction path with
  | single e => exact caller ok e
  | next _ e ih => exact ⟨ih.1, (caller ok e).2⟩

theorem public_root (ok : accept files = some r)
    {x y : Key} (entry : x ∈ r.exports) (path : Path r x y) : x ∈ dispatch := by
  apply (restricted_path ok path).1.resolve_right
  intro same
  subst x
  have absent : hostLoop ∉ dispatch ++ other := by decide
  exact absent ((accept_exact.mp ok).2.1.mem_iff.mp entry)

#print axioms accept_exact
#print axioms file_covered
#print axioms public_exact
#print axioms call_counts
#print axioms restricted_path
#print axioms public_root

end Omega.Synchronization.Psi.GuardInventory
