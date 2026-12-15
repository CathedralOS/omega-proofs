import PsiLoopSource

open Omega.Synchronization.Compiler.LoopSource

-- Supply the unchanged wrapping_collatz_max/main.omg as the sole argument.
private def collatz : List State :=
  [⟨"main", .goto "outer_"⟩,
   ⟨"outer_", .op "Wrapping::le_plain_right" (.branch (.goto "begin_start") (.goto "done"))⟩,
   ⟨"begin_start", .goto "inner_"⟩,
   ⟨"inner_", .op "Wrapping::ne_plain_right"
      (.branch (.op "Wrapping::lt_plain_right" (.branch (.goto "even_or_odd") (.goto "settle")))
        (.goto "settle"))⟩,
   ⟨"even_or_odd", .op "Wrapping::bitand_plain_right"
      (.op "Wrapping::eq_plain_right" (.branch (.goto "even") (.goto "odd")))⟩,
   ⟨"even", .op "Wrapping::shr_plain" (.goto "inner_step")⟩,
   ⟨"odd", .op "Wrapping::mul_plain_right" (.op "Wrapping::add_plain_right" (.goto "inner_step"))⟩,
   ⟨"inner_step", .op "Wrapping::add_plain_right" (.goto "inner_")⟩,
   ⟨"settle", .op "Wrapping::gt" (.branch (.goto "record") (.goto "advance"))⟩,
   ⟨"record", .goto "advance"⟩,
   ⟨"advance", .op "Wrapping::add_plain_right" (.goto "outer_")⟩,
   ⟨"done", .done⟩]

private def other := "use {omega}/language/core/numeric/numeric_policy.omg;
  machine main() terminates? {
    transition { _ -> cycle_(18446744073709551615 as + |numeric_policy|::Wrapping) }
    machine cycle_(v: u64 in |numeric_policy|::Wrapping) terminates? {
      transition v < 4 { true -> final_(v + 8, v >> 63), _ -> cycle_(v * 5 + 9) }
    }
    machine final_(x: u64 in |numeric_policy|::Wrapping, y: u64 in |numeric_policy|::Wrapping)
      terminates? {}
  }"

private def otherExpected : List State :=
  [⟨"main", .goto "cycle_"⟩,
   ⟨"cycle_", .op "Wrapping::lt_plain_right" (.branch
     (.op "Wrapping::add_plain_right" (.op "Wrapping::shr_plain" (.goto "final_")))
     (.op "Wrapping::mul_plain_right" (.op "Wrapping::add_plain_right" (.goto "cycle_"))))⟩,
   ⟨"final_", .done⟩]

private def refused : List (String × String) :=
  [("use {omega}", "use other.omg; use {omega}"), ("{omega}", "{local}"),
   ("numeric_policy.omg;", "numeric_policy.omg as numeric_policy;"),
   ("machine main()", "public machine main()"), ("machine main()", "machine start()"),
   ("main() terminates?", "main()"), ("done() terminates?", "done()"),
   ("terminates?", "terminates ?"), ("u64 in", "i64 in"), ("::Wrapping", "::Saturating"),
   ("|numeric_policy|", "|alias|"), ("as + |", "as +|"), ("::", ": :"),
   ("->", "- >"), ("<=", "< ="), ("!=", "! ="), ("==", "= ="), ("&&", "& &"),
   (">>", "> >"), (">>", ">//joined\n>"), ("&&", "&//joined\n&"),
   ("+ 1", "+% 1"), ("n * 3 + 1", "n * (3 + 1)"), ("n * 3 + 1", "n * 3 +"),
   ("n & 1 == 0", "n && 1 == 0"), ("steps > best", "steps > missing"),
   ("n != 1", "n != 01"), ("n != 1", "n != 18446744073709551616"),
   ("n >> 1", "n >> 64"), ("n >> 1", "n >> 1u64"),
   ("start, best, n >>", "start, best, absent >>"), ("1 as +", "start as +"),
   ("true -> record", "true -> missing"), ("_ -> done()", "_ -> main()"),
   ("_ -> done()", "_ -> done(start)"), ("_ -> done()", "_ -> done(,)"),
   ("advance(start, best)", "advance(start)"), ("start, best)", "start, best,)"),
   ("best: u64", "start: u64"), ("machine done()", "machine outer_()"),
   ("done()", "main()"), ("done()", "true()"), ("done()", "_()"), ("done()", "numeric_policy()"),
   ("start", "done"), ("best", "numeric_policy"), ("steps", "u64"),
   ("n & 1", "steps & unknown"), ("n >> 1", "inner_()"), ("n * 3 + 1", "lock()"),
   ("machine done() terminates? {}", "machine done() terminates? { lock(); }"),
   ("machine done() terminates? {}",
    "machine done() terminates? {} machine dead() terminates? { transition { _ -> missing() } }"),
   ("machine done() terminates? {}",
    "machine done() terminates? {} machine dead() terminates? { wait(); }"),
   ("machine done() terminates? {}", "machine done() terminates? { machine more() {} }"),
   ("machine done() terminates? {}", "machine done() terminates? {")]

private def rejectBytes (bytes : ByteArray) (label : String) : IO Unit :=
  unless (parse bytes).isNone do throw (IO.userError s!"unexpected acceptance of {label}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected path to wrapping_collatz_max/main.omg")
  let bytes ← IO.FS.readBinFile path
  unless parse bytes = some collatz do throw (IO.userError "wrong sample flow")
  unless parse other.toUTF8 = some otherExpected do throw (IO.userError "wrong argument order")
  let some source := String.fromUTF8? bytes | throw (IO.userError "invalid sample encoding")
  for (before, after) in refused do
    let changed := source.replace before after
    if changed = source then throw (IO.userError s!"mutation did not apply to {before}")
    rejectBytes changed.toUTF8 s!"{before} changed to {after}"
  rejectBytes (source ++ "machine extra() {}").toUTF8 "extra machine"
  rejectBytes (source ++ "/*").toUTF8 "unfinished block comment"
  rejectBytes (source ++ "->").toUTF8 "unfinished statement"
  rejectBytes ((source ++ "//").toUTF8.push 0) "NUL within a comment"
  rejectBytes ((source ++ "//").toUTF8.push 255) "non-ASCII within a comment"
  IO.println s!"LoopSource checked {collatz.length} original states, a second program and {refused.length + 5} refusals"
