# Ordinary compiler compatibility

V6.1 measures what an ordinary publication would need to prove. It keeps
[v6](PSISYNC-V6.md) strict. Ordinary launches still obey their existing
trust and progress checks. A report has no authority to launch code.

[Hosted admission](PSISYNC-HOST.md) now applies a separate serial gate
when Rust installs a program for ordinary Psi execution.
[Shared Rust input admission](PSISYNC-NATIVE-INPUT.md) checks direct
and instance execution, both Rust native product paths and newly
emitted components. The [self-host publication check](PSISYNC-V6.2.md#self-host-translation-check)
compares the checked tape and appended operations. The table below tracks the stronger end-to-end v6 source guarantee.

## Boundaries

| Family | Where the report is produced | Mandatory v6 admission |
| --- | --- | --- |
| v6 compiler | Exact source, generation and proposal checked at compile and load | Yes |
| Rust interpreter | In-memory module closure and saved semantic byte decoding, before receiver trust | No |
| Rust native | Same closed module for published products and received artifacts | No |
| Self-host Psi | Checked IR capture, operation append and saved operation decode | No |
| Self-host native | Local and replay progress capture before target lowering | No |
| Self-host Wasm | Same checked body capture before target lowering | No |

These are integration points. Completeness of the entry inventory and
coverage of raw, synthesized and post-optimization bodies remain open.
The previous independent rejection of explicit worker operations in
ordinary target emission and raw saved execution remains in force.

## What Lean checks

The Rust report contains an ordered byte per projected row, a count of
rows, a count of nonzero rows and the one-based position and tag of the
first such row. Both first fields are zero when the map is neutral.
Rows include operation, terminator and contract observations. They are
in declaration order, including dormant blocks. Their positions are
unrelated to runtime scheduling. An operation may contribute several
rows. Compiler Psi tag numbers denote **obligation categories**. In
particular 38 includes external calls, 121 includes a possible suspension
or blocking contract, and 255 indicates an unknown or incomplete input.

[The checker](PsiCompatibilityCheck.lean) reconstructs the summary from
all bytes and refuses empty, malformed and inconsistent maps. The
[absence rule](PsiCompatibility.lean) proves that a passing map is
nonempty and every row is neutral. Any nonzero row excludes acceptance.
The rule composes across concatenation and excludes a blocked group with
a witness in the projection.

This proof is about the supplied map. A producer that omits a row and
recomputes the counts can still present a consistent map. The proof does
not identify a report with executable bytes, establish faithful extraction
or prove that every concrete blocked group has such a witness. Self-host
records currently carry summaries in memory. There is no independent
replay of their complete row sequence at launch.

## Reproduce

Set OMEGA to the paired source tree. Set PSISYNC_OMEGA_BIN to its built
Rust omega executable to exercise fresh publication, saved reload and
six provider fixtures as part of the synchronization suite.

```sh
PSISYNC_OMEGA_BIN="$OMEGA/target/debug/omega" python3 -B verify_soundness.py --synchronization "$OMEGA"
```

Without that variable the suite runs the proof, corruption controls and
source census without building or executing a compiler binary. The
census invokes v6 on every main.omg in the three tracked trees.
It runs the diagnostic tokenizer only after rejection. Its classification
never changes admission. The application source census examines individual
entry files. Ordinary product builds must instead use the corresponding
build.omg so dependencies and entry bindings are resolved.

## Workload findings

Of 1,968 source entry files, only the two copies of the Boolean example
satisfied v6. The leading diagnostic groups were as follows.

| First difference from the v6 grammar | Applications | Programs | Specification |
| --- | ---: | ---: | ---: |
| First import | 4 | 304 | 436 |
| Machine before required imports | 0 | 11 | 401 |
| Data declaration before required imports | 0 | 39 | 268 |
| Diagnostic tokenizer could not classify | 0 | 7 | 189 |
| Public declaration before required imports | 0 | 5 | 108 |
| Constant before required imports | 0 | 1 | 34 |
| Other initial declaration | 0 | 0 | 130 |
| Source size | 0 | 18 | 2 |
| Missing declaration | 0 | 2 | 3 |
| Cell declaration | 0 | 0 | 3 |
| Entry or body | 0 | 0 | 1 |
| Certified by v6 | 0 | 0 | 2 |

Import resolution is the first obstacle for 744 entries. Removing it
alone establishes no lower bound on the number of newly safe programs.
The source census includes intentionally invalid fixtures. It is separate
from the ordinary artifact measurements below.

## Ordinary publication and reload

The [paired Omega revision](https://github.com/CathedralOS/Omega/commit/2a0ac5b4c7f86ecf1e0bede1c260ba1e754114e5)
exposes the Rust projection through the existing build report and Psi
inspection commands. For example, run the following in omega-proofs
with OMEGA and PSISYNC_OMEGA_BIN set as above.

```sh
set -eu
work=$(mktemp -d)
"$PSISYNC_OMEGA_BIN" --emit-psi "$work/app.psi" --report-file "$work/fresh.txt" "$OMEGA/samples/spec/language/atomic_boolean_store/main.omg"
"$PSISYNC_OMEGA_BIN" psi inspect --artifact "$work/app.psi" > "$work/saved.txt"
python3 -B verify_soundness.py --psi-reports "$work/fresh.txt" "$work/saved.txt"
```

The command checks each projection separately. A nonzero obligation
is a valid **report** and has a successful diagnostic exit code.
It has no status as an admitted executable. The integration test also
compares the publication and reload maps byte for byte. It checks a
unit entry and an AtomicBool program, followed by all six saved provider
fixtures. Four contain external calls. Two have no projected effects.

The following measurements are for Linux x86-64. The new Rust compiler
produced the sample and runner images. The existing workspace compiler
produced the other application images. The newly built reader processed
the saved bytes. Every recorded map was checked independently in Lean.

| Entry | Projected rows | Obligations | First category |
| --- | ---: | ---: | --- |
| program_launch_grant/valid/main.omg | 512 | 0 | None |
| atomic_boolean_store/main.omg | 524 | 3 | Fence |
| source/application/psi-sync-runner | 6,056 | 32 | External call |
| source/application/ocreq | 34,230 | 122 | Possible suspension or blocking |
| source/application/construction | 129,889 | 166 | Possible suspension or blocking |

The runner has 18 external-call and 14 possible-blocking rows. The
corresponding counts are 53 and 69 for ocreq and 64 and 102 for
construction. A service contract can account for several rows. An
external call may re-enter the program, wait for internal work or invoke
a provider. Proving which providers are external-only and which blockers
are internal is necessary before lifting the restriction on these entries.
No effect category is silently discharged.

The fourth build, source/application/build.omg, exceeded a 215-second
limit with default optimization and a 440-second limit with optimization
disabled. Neither run produced a publication. Its ordinary effect count
is unknown. Both attempts are excluded from the table. No application
received a certified executable through ordinary compilation.

The source register therefore remains at 3 of 21 restricted categories,
1 of 6 reviewed execution families with mandatory v6 admission and eight
reviewed trust groups for the strict path. The report reader and both
producers are outside that path. Before enabling rejection on ordinary
launches, bind the complete projection to the executed image, distinguish
internal waits from declared host blocking, and establish preservation
across ordinary optimizations and runtime dispatch. Retain the current
source and generation checks throughout that work.
