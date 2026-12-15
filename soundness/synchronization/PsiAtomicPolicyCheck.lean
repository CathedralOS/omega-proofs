import PsiAtomicPolicy

open Omega.Synchronization.Compiler.AtomicPolicy

-- A narrow source review of the two order matrices, after decoding.
-- Require unique table starts and reject unrecognized alternatives.
private def between (s left right : String) : Option String := do
  let [_, rest] := s.splitOn left | none
  let value :: _ :: _ := rest.splitOn right | none
  return value

private def names := ["NoOrdering", "Receive", "Publish", "ReceivePublish", "GlobalOrder"]

private def rust (s wire : String) : Option Matrix := do
  let mapping ← between wire "Ordering: MemoryOrdering, \"MemoryOrdering\" {\n        " "\n    }"
  let codes := names.zipIdx 1
  guard (mapping == String.intercalate ", " (codes.map fun (key,i) => s!"{i} => {key}") ++ ",")
  let parse := fun (part : String) => (part.splitOn " | ").mapM fun token => do
    let some (_,n) := codes.find? (fun (key,_) => token == "Self::" ++ key) | none
    return n
  let simple := fun (op : String) => do
    let body ← between s ("pub const fn valid_for_" ++ op ++
      "(self) -> bool {\n        matches!(self, ") ")\n    }"
    parse body
  let cmp ← between s ("pub const fn valid_compare_exchange_failure(self, success: Self) -> bool {\n" ++
    "        match success {\n") "\n        }\n    }"
  let arms := (cmp.replace "{\n                matches!" "matches!").replace ")\n            }" "),"
  let lines := arms.splitOn "\n"
  guard (lines.length == names.length)
  let failures ← (names.zip lines).mapM fun (key, line) => do
    let head := "            Self::" ++ key ++ " => matches!(self, "
    guard (line.startsWith head && line.endsWith "),")
    parse (((line.drop head.length).dropEnd 2).toString)
  return (← simple "load") :: (← simple "store") :: failures

private def omega (s : String) : Option Matrix := do
  let parse := fun (field part : String) => (part.splitOn " || ").mapM fun token => do
    let head := field ++ " == "
    let some n := ((token.drop head.length).dropEnd 2).toString.toNat? | none
    guard (token == head ++ toString n ++ "u8")
    return n
  let cmp ← between s
    "machine sync_cmpxchg_orderings_legal(\n    success: u8,\n    failure: u8\n) -> bool {\n    match success {\n"
    "\n        _ -> false\n    }\n}"
  let lines := cmp.splitOn "\n"
  guard (lines.length == names.length)
  let failures ← (lines.zipIdx 1).mapM fun (line, i) => do
    let head := "        " ++ toString i ++ "u8 -> "
    guard (line.startsWith head && line.endsWith ",")
    parse "failure" ((line.drop head.length).dropEnd 1).toString
  let body ← between s "machine sync_atomic_access_tag(" "\nmachine sync_observe_operation("
  let [_,load,store] := body.splitOn "match ord.status == |codec|::CODEC_OK && (" | none
  let simple := fun (arm : String) (tag : Nat) => do
    let test :: _ :: _ := arm.splitOn (") {\n                                        true -> " ++
      toString tag ++ "u8,\n                                        false -> 255u8\n") | none
    parse "ord.value" test
  let check := "match fail.status == |codec|::CODEC_OK && sync_cmpxchg_orderings_legal(succ.value, fail.value) {\n" ++
    "                                        true -> 74u8,\n                                        false -> 255u8\n"
  guard ((body.splitOn check).length == 3)
  guard (body.contains "3u8 -> 75u8,\n                                4u8 -> 73u8,")
  return (← simple load 71) :: (← simple store 72) :: failures

-- These narrow source checks detect changes to the connection between
-- illegal orderings, ordinary refusal and private guest loan construction.
private def guards (mandatory : Bool) (walker access loans : String) : Option Unit := do
  if mandatory then
    let [_, _] := walker.splitOn r#"fn reviewed_boundary(module: &TerminalModule, id: BoundaryMachineId) -> bool {
    use terminal_psi::CheckedBoundaryExecution::*;
    let Some(decl) = module.boundary_machine(id) else {
        return false;
    };
    if !decl.published_synchronous_entries.is_empty() {
        return false;
    }
    // A requirement without a checked callable cannot select a sealed operation.
    // Its actual supply still needs independent installation admission.
    let Some(callable) = &decl.declaration else {
        return true;
    };
    match callable.execution {
        OwnedActivation(_)
        | StaticInterruptInstall
        | StaticInterruptContext
        | StaticInterruptBeginCompletion
        | StaticInterruptFinishCompletion
        | StaticInterruptArrivalFrame => false,
        Provider
        | NumericPrimitive
        | LayoutTargetFacts
        | HostedPrimitive { .. }
        | AccessInitialize
        | AccessMoveOut
        | AccessRelocate
        | AccessView
        | EmptyRunRelease
        | RunPartition(_)
        | RunSlice(_)
        | ByteRun(_)
        | ZeroedRun { .. } => true,
    }
}

fn reviewed(row: SynchronizationRow) -> bool {
    match row {
        SynchronizationRow::Other(0) => true,
        SynchronizationRow::MayBlock => true,
        SynchronizationRow::CallerTransfer => true,
        SynchronizationRow::Atomic(_) => true,
        SynchronizationRow::CatalogCall => true,
        SynchronizationRow::BoundaryCall(_) => true,
        SynchronizationRow::ProcessExit(_) => true,
        SynchronizationRow::Other(_) => false,
    }
}

fn reviewed_for_publication(row: SynchronizationRow) -> bool {
    reviewed(row) || matches!(row, SynchronizationRow::Other(141 | 142))
}

fn first_unreviewed_with(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admit_row: impl Fn(SynchronizationRow) -> bool,
) -> Option<(u64, u8)> {
    let caller = std::cell::LazyCell::new(
        || matches!(root, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id)),
    );
    let mut rejected = None;
    visit_at(module, root, |machine, row| {
        if rejected.is_some() {
            return;
        }
        let accepted = match row {
            SynchronizationRow::BoundaryCall(id) | SynchronizationRow::ProcessExit(id) => {
                reviewed_boundary(module, id)
                    || (matches!(row, SynchronizationRow::BoundaryCall(_))
                        && module.activation_operation(id).is_some()
                        && *caller)
            }
            _ => admit_row(row),
        };
        if !accepted {
            rejected = Some((machine.map_or(0, |body| body.id.get()), row.tag()));
        }
    });
    rejected
}

/// Check every body before Psi execution. The caller selects the actual root.
/// Typed boundary calls and completion sites still require separate
/// installation and provider checks.
pub fn first_unreviewed_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    first_unreviewed_with(module, root, reviewed)
}

/// Check every body before Psi publication or native lowering. Checked hardware
/// assembly (`141`, `142`) is verified against the target architecture in
/// native Stage 01, while the Psi interpreter still refuses it via
/// [`first_unreviewed_row`].
pub fn first_unreviewed_publication_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    first_unreviewed_with(module, root, reviewed_for_publication)
}

/// Reject unsupported executable content before writing any Psi bytes.
/// Cohorts and components may have no default entry. A representative
/// machine checks membership only. All bodies are scanned, and the host
/// must independently admit the actual root and its provider installation.
pub fn admit_psi_publication(module: &TerminalModule) -> Result<(), String> {
    let root = module.entry.or_else(|| {
        module
            .machines
            .first()
            .map(|body| TargetMachineCallable::Machine(body.id))
    });
    if let Some((machine, tag)) = first_unreviewed_publication_row(module, root) {
        return Err(format!(
            "Psi synchronization admission refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}"# | none
  else
    let [_, _] := walker.splitOn r#"pub fn first_disallowed_ordinary_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    let mut rejected = None;
    visit_at(module, root, |machine, row| {
        if matches!(row, SynchronizationRow::Other(170..=176 | 255)) && rejected.is_none() {
            rejected = Some((machine.map_or(0, |body| body.id.get()), row.tag()));
        }
    });
    rejected
}"# | none
  let [_, _] := walker.splitOn r#"        AtomicAccess { event, .. } if event.ordering_is_legal() => {
            return SynchronizationRow::Atomic(*event);
        }
        AtomicAccess { .. } => 255,
        AtomicFence { .. } => 76,"# | none
  let [_, _] := access.splitOn r#"        let guest_atomic = match backing {
            Some(ScalarCell::Local(_)) => true,
            Some(ScalarCell::Resident { backing, .. }) => {
                is_guest_atomic_backing(backing.as_ref(), scalar_type)
            }
            None => false,
        };
        if !guest_atomic {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "atomic access requires a local scalar cell",
            ));
        }"# | none
  let [_, _] := loans.splitOn r#"            if !home.is::<GuestScalarHome>()
                && !home
                    .downcast_ref::<ComponentScalarView>()
                    .is_some_and(|parent| parent.access.atomic == Some(atom))
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "component atomic loan requires the original guest cell",
                ));
            }
        }
        Ok(ScalarCell::Resident {
            scalar_type: *scalar_type,
            backing: Rc::new(ComponentScalarView {
                original: Rc::clone(backing),
                lifetime: Rc::downgrade(&self.0),
                access,
                scalar_type: *scalar_type,
            }),
        })
    }
}

pub(crate) fn is_guest_atomic_backing(
    backing: &dyn TerminalScalarBacking,
    scalar_type: ScalarType,
) -> bool {
    let home: &dyn std::any::Any = backing;
    home.is::<GuestScalarHome>()
        || home
            .downcast_ref::<ComponentScalarView>()
            .is_some_and(|view| {
                view.access
                    .atomic
                    .is_some_and(|atom| atom.scalar_type() == scalar_type)
            })
}"# | none
  return ()

def main (args : List String) : IO Unit := do
  let mandatory := args.head? == some "--mandatory"
  let args := if mandatory then args.drop 1 else args
  let [core, wire, machine, walker, access, loans] := args
    | throw (IO.userError "Expected ordering, wire, projection, walker, access and loan sources")
  let some () := guards mandatory (← IO.FS.readFile walker) (← IO.FS.readFile access) (← IO.FS.readFile loans)
    | throw (IO.userError "Unexpected atomic order or guest backing guard")
  let some r := rust (← IO.FS.readFile core) (← IO.FS.readFile wire)
    | throw (IO.userError "Unexpected Rust atomic order syntax")
  let some s := omega (← IO.FS.readFile machine)
    | throw (IO.userError "Unexpected Omega atomic order syntax")
  unless review r && review s do throw (IO.userError "Unreviewed atomic order policy")
  IO.println "Both decoded atomic order matrices match the verified policy."
