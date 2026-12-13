import PsiHostedAdmission

open Omega.Synchronization.Compiler.Hosted

-- Accept only the exact signature, one match, numeric literal pairs,
-- two result expressions and the mandatory catch-all. This reader is
-- deliberately narrower than Rust's pattern language.
private def byte (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n < 256 && toString n == s)
  return n

private def arm (line : String) : Option ((Nat × Nat) × Bool) := do
  let [key, result] := line.splitOn ") => " | none
  let [tag, fact] := key.splitOn ", " | none
  guard (tag.startsWith "        (")
  let dormant ← match result with
    | "true," => some false
    | "!live," => some true
    | _ => none
  return ((← byte (tag.drop 9).toString, ← byte fact), dormant)

private def parse (source : String) : Option Policy := do
  let [_, _] := source.splitOn r#"            if self.bodies[slot].rows.contains(&(111, 10)) {
                live.fill(true);
                break;
            }
"# | none
  let [_, _] := source.splitOn r#"        let all_live = live.iter().all(|active| *active);
        for (slot, body) in self.bodies.iter().enumerate() {
            if body.rows.is_empty()
                || (live[slot] && !all_live && body.rows.contains(&(111, 10)))
"# | none
  let [_, body] := source.splitOn "\nfn allowed(" | none
  let [rules, _] := body.splitOn "\n        _ => false,\n    }\n}\n" | none
  let "tag: u8, fact: u8, live: bool) -> bool {" :: "    match (tag, fact) {" :: lines :=
    rules.splitOn "\n" | none
  lines.mapM arm

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the Rust host decision source")
  let source ← IO.FS.readFile path
  let some rules := parse source | throw (IO.userError "Unexpected Rust decision syntax")
  unless review rules do throw (IO.userError "Unreviewed Rust admission table")
  IO.println "Reviewed Rust serial admission table and default refusal."
