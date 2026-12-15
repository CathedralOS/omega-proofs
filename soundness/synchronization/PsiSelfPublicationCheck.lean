import PsiSelfPublication

open Omega.Synchronization.Compiler.LocalPsi

-- The five refusal expressions are parsed by the proof module. The
-- surrounding source checks are drift alarms, supplemented by whole-file
-- pins. They do not justify arbitrary syntax or an unreviewed binary.
private def once (s p : String) : Bool := (s.splitOn p).length == 2

private def between (s first last : String) : Option String := do
  let [_,after] := s.splitOn first | none
  let [before,_] := after.splitOn last | none
  return before

private def squash (s : String) : String :=
  String.intercalate " " (((s.splitOn "\n").map fun line => line.trimAscii.toString).filter (· != ""))

private def fields : List String :=
  ["service", "boundary_machine", "boundary_demand", "boundary_candidate",
   "boundary_envelope", "provider_selection", "provider_export", "external_provider",
   "provider_candidate", "provider_instance_requirements", "callable_descriptor"]

private def policy (source : String) : Option (List Test) := do
  let decl ← between source "machine local_declarations(" "\npublic machine admit_local_publication("
  let expr := String.intercalate " && " (fields.map fun name => "counts." ++ name ++ "_count == 0")
  guard (fields.length == 11 && squash decl == "counts: @|catalog|::ModuleSectionCounts ) -> bool { " ++ expr ++ " }")
  let fn ← between source "public machine admit_local_publication(" "\nmachine write_sync_layout_machines("
  let [setup,rest] := fn.splitOn "            transition {\n" | none
  let [clauses,finish] := rest.splitOn "                _ -> {\n" | none
  guard (squash setup == squash r#"    bytes: @[u8],
    expected: @|closed|::TerminalPsiIdentity,
    entry: u64,
    machines: u64
) -> LocalPublication {
    mutable identities: [|prefix|::IdentitySlot; 8192];
    mutable declarations: [u8; 65536];
    mutable metadata: |publication|::PublishedEntryMetadata;
    mutable tables: |catalog|::ModuleCatalogTables;
    match |mi|::read(bytes, |closed|::default_load_limits(), @mutable identities[..], @mutable declarations[..], @mutable metadata, @mutable tables) {
        |mi|::ModuleInspection::Module { summary } -> {
            let start: u64 = summary.sections.semantic_start;
            let len: u64 = summary.sections.semantic_len;
            let selected: u64 = match summary.entry {
                |prefix|::CallableEntry::Machine { id } -> id,
                _ -> 0u64
            };
            let identity: |closed|::TerminalPsiIdentity = |closed|::TerminalPsiIdentity {
                vocabulary_marker: summary.identity.vocabulary_marker,
                program_fingerprint: summary.identity.program_fingerprint
            };"#)
  guard (squash finish == squash r#"let scope: |closed|::InvocationCodeScope = |closed|::InvocationCodeScope { has_scope: false, owner_token: 0u64 };
                    LocalPublication::Admitted { module: |closed|::closed_local(identity, scope, start, len) }
                }
            }
        },
        _ -> LocalPublication::Refused
    }
}"#)
  let body ← between source "public machine synchronization_free(" "\n// Stage 07 publishes"
  guard (once body "summary.matched_seal_count != summary.seal_count" &&
    once body "observe_global_sync_rows(summary, machines, @mutable stats," &&
    once body "scan_machines_sync(semantic, machines, false, |machine_body|::SYNC_SCAN_STATS, @mutable stats, @mutable unused[..0u64], 0u64);" &&
    once body "stats.out_ok && stats.rows > 0u64 && stats.obligations == 0u64 && !stats.has_slots")
  parsePolicy ((clauses.trimAscii.toString.splitOn "\n").map fun line => line.trimAscii.toString)

private def caller (source : String) : Bool :=
  let fn := (between source "public machine publish_for_entry(" "\n    machine translate_machines(").getD ""
  once source "result: failed_publish_result(error_code, entry_machine_id, machine_count)," &&
  once source "publish_for_entry(resolved, typed, program, verdict, custody, \"\", workspace, output)" &&
  once source "let custody_result: CanonicalPsiCustodyPublishResult = publish_canonical_psiart_with_custody(" &&
  once fn "ok: true," && once fn "let machine_count: u64 = program.machine_count as u64;" &&
  once fn "let entry_id: u64 = select_entry(resolved, program, entry_name);" &&
  once (squash fn) (squash r#"workspace.input.entry = |semantic_prefix|::CallableEntry::Machine { id: entry_id };
    let published: |canonical_publish|::CanonicalPublishResult = |canonical_publish|::publish_canonical_psiart_v4(
        @workspace.input,
        @mutable workspace.scratch,
        output
    );
    transition !published.ok || published.written == 0u64 || published.written > output.length {
        true -> failed_custody_result(CANONICAL_PUB_ENCODE_FAILED, entry_id, machine_count),
        false -> {
            let expected: |closed_module|::TerminalPsiIdentity = |closed_module|::TerminalPsiIdentity {
                vocabulary_marker: VOCABULARY_MARKER_V4,
                program_fingerprint: published.fingerprint
            };
            match |report|::admit_local_publication(
                    @output[..published.written],
                    @expected,
                    entry_id,
                    machine_count
                ) {
                |report|::LocalPublication::Refused ->
                    failed_custody_result(CANONICAL_PUB_ENCODE_FAILED, entry_id, machine_count),
                |report|::LocalPublication::Admitted { module } ->
                    CanonicalPsiCustodyPublishResult {
                        result: CanonicalPsiPublishResult {
                            ok: true,
                            error_code: CANONICAL_PUB_OK,
                            written: published.written,
                            entry_machine_id: entry_id,
                            machine_count: machine_count
                        },
                        fingerprint: published.fingerprint,
                        closed_module: module
                    }
            }"#)

private def envelope (s : String) : Bool :=
  once s "|stage07_canonical|::publish_canonical_psiart(" &&
  once s "|stage07_canonical|::publish_for_entry(" &&
  once s "ok: published.result.ok," && once s "written: published.result.written," &&
  once s "entry_machine_id: published.result.entry_machine_id," &&
  once s "fingerprint: published.fingerprint"

-- Both compiler routes have to attach the decision before returning the
-- output. Check the independent Rust preparations, component rosters, direct
-- and reloaded cohorts, and exact agreement before sharing a portable file.
private def rust (checked output : String) : Bool :=
  once checked "terminal_codec::admit_psi_publication(module.module()).map_err(PublicationError::Semantic)?;" &&
  once output "terminal_codec::admit_psi_publication(self.artifact.semantic_module())?;" &&
  once output "for component in execution.components()? {\n                terminal_codec::admit_psi_publication(component.artifact().semantic_module())?;" &&
  once output "pub fn into_loaded(self) -> Result<LoadedPsiProgram, String> {\n        self.admit_publication()?;" &&
  once output "pub fn spill(self) -> Result<SpilledPsiProgram, String> {\n        self.admit_publication()?;" &&
  once output "decoded.manifest().identity() != expected_identity" &&
  once output "semantic| decoded.view().identity() != semantic" &&
  once output "terminal_codec::admit_psi_publication(decoded.semantic_module())?;" &&
  once output "let (first, rest) = products" &&
  once output "terminal_codec::admit_psi_publication(artifact.semantic_module())?;\n        if !path" &&
  once output "other.manifest() != expected_manifest || other.to_bytes() != bytes" &&
  once output "terminal_codec::admit_psi_publication(root.psi_artifact().semantic_module())?;" &&
  once output "for component in components {\n            terminal_codec::admit_psi_publication(component.artifact().semantic_module())?;"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected an Omega checkout")
  let omega := System.FilePath.mk path
  let root := omega / "source/subsystems/compiler"
  let compiler := omega / "source-rust/subsystems/compiler"
  let checked ← IO.FS.readFile (compiler / "source-to-psi/representations/checked-program/checked_program.rs")
  let output ← IO.FS.readFile (compiler / "build/publication/output.rs")
  unless rust checked output do throw (IO.userError "Changed Rust publication gate")
  let codec ← IO.FS.readFile (root / "psi/artifact/codec/module_psi_report.omg")
  let stage ← IO.FS.readFile (root / "source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg")
  let front ← IO.FS.readFile (root / "source-to-psi/source_to_psi_envelope.omg")
  unless policy codec == some tests do throw (IO.userError "Changed local synchronization policy")
  unless caller stage do throw (IO.userError "Changed local publication decision")
  unless envelope front do throw (IO.userError "Changed application or source publication")
  let changes := [
    (0, "counts.provider_candidate_count == 0", "true"),
    (0, "summary.sections.has_publication", "true"),
    (0, "len > bytes.length - start", "false"),
    (0, "selected != entry", "false"),
    (0, "summary.counts.machine_count != machines", "false"),
    (0, "psi_identity_eq(@identity, expected)", "psi_identity_eq(@identity, @identity)"),
    (0, "!synchronization_free(@bytes[start..start + len], @summary, @tables)", "false"),
    (0, "stats.obligations == 0u64", "true"), (0,"!stats.has_slots","true"),
    (0, "stats.rows > 0u64","true"), (0,"!local_declarations(@summary.counts)","false"),
    (0, "closed_local(identity, scope, start, len)", "closed_local(identity, scope, 0, len)"),
    (1, "@output[..published.written]", "@output[..]"),
    (1, "written: published.written,", "written: output.length,"),
    (1, "closed_module: module", "closed_module: empty_closed_module_meta()"),
    (2, "ok: published.result.ok,", "ok: true,"),
    (2, "|stage07_canonical|::publish_for_entry(", "unchecked("),
    (3, "admit_psi_publication(module.module())", "unchecked(module.module())"),
    (4, "admit_psi_publication(self.artifact.semantic_module())", "unchecked()"),
    (4, "component.artifact().semantic_module()", "root.psi_artifact().semantic_module()"),
    (4, "self.admit_publication()?;", ""),
    (4, "decoded.manifest().identity() != expected_identity", "false"),
    (4, "decoded.view().identity() != semantic", "false"),
    (4, "admit_psi_publication(decoded.semantic_module())", "unchecked()"),
    (4, "other.to_bytes() != bytes", "false"),
    (4, "admit_psi_publication(artifact.semantic_module())", "unchecked()"),
    (4, "admit_psi_publication(root.psi_artifact().semantic_module())", "unchecked()")]
  for (i,x,y) in changes do
    let passed := match i with
      | 0 => policy (codec.replace x y) == some tests
      | 1 => caller (stage.replace x y)
      | 2 => envelope (front.replace x y)
      | 3 => rust (checked.replace x y) output
      | _ => rust checked (output.replace x y)
    if passed then throw (IO.userError s!"Accepted publication change at {x}")
  IO.println s!"Parsed local publication policy and refused {changes.length} publication changes."
