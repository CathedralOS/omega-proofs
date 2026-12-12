# Ordinary Psi dispatch and workload coverage

An ordinary Psi artifact describes boundary calls. Only installation decides
whether they invoke a local provider, a component or the host. A declaration
that a machine may block does not identify which case occurs. This is why
the [publication report](PSISYNC-V6.1.md) alone cannot settle the runner's
32 obligations.

## Status

The Rust interpreter now projects the actual installation **before its first
instruction**. The full output of `omega run --keep` includes this projection
in `psi.dispatch` alongside the retained `program.oterm`. The checker reads
the projection of that image and the installation. It never reads a guest
event log. The installation is computed for the ordinary host run even
when the user does not request retained files.

This is a reporting phase. A positive result establishes a property of
the projected serial machine. It does not authorize a launch. The ordinary
host can run programs outside this profile. The existing [v6 compiler](PSISYNC-V6.md)
still requires admission, generation and source identity at load.

## What is checked

[PsiSerialDispatch](PsiSerialDispatch.lean) checks the ordered publication
tags against every installed row, including rows in dormant machines.
A neutral map uses the same serial semantics with no separate origin
evidence. An empty or inconsistent map fails. The installation additionally
identifies the entry, the first zero-based row of each body and outgoing
calls. Body intervals must partition the projection. IDs must be nonzero
and unique. Targets must exist. Direct calls, no-normal transfers, owned
cleanups and installed local provider calls contribute edges.

| Tag | Fact | Meaning |
| ---: | ---: | --- |
| 0 | 0 | Ordinary local computation |
| 121 | 1 | May-block declaration only |
| 38 | 2 | Call to a selected local provider |
| 38 | 3 | Completion routed to a local provider |
| 38 | 4 | Bound descriptor adapter |
| 38 | 5 | Process exit bound to the isolated domain |
| 38 | 253 | Uninstalled import in a provably unreachable body only |

Every other combination fails even in a dormant body. In particular, a
suspension crossing, a must-block promise, a callback or an indirect call
cannot be justified by a may-block declaration. Component installations
are outside this profile. Host selection follows the adapter that actually
bound the slot after ABI checks. Exit resolution uses the primitive's
public requirement and the interpreter's completion resolution.

The checker proposes a live set and verifies closure from the entry.
`included` proves that all machines reachable by any number of calls are
inside the set. `exclusion` proves that the only unresolved row allowed is
an uninstalled import outside every such path. A newly added edge to such
a helper causes rejection. The serial model overapproximates control flow
by permitting any active row at every running step. The sponsor may pause
or resume and the host may wait forever. `graph_safe` excludes internal
blocking and reentry for every reachable state in this model. There is no
termination, fairness or external progress claim.

## Self-host correspondence

The compiler and saved wire formats use different tag spaces. The
[Lean reader](PsiSelfProjectionCheck.lean) parses the classifier bodies in
`source/subsystems/compiler/psi/sync-executable/report.omg`. It interprets
ordered ranges, equality, alternatives, the atomic event selector and the
unknown fallback. It checks all 256 input tags, all 4,096 saved opcode and
event combinations and all 256 terminator tags against the independent
[review table](PsiSelfProjection.lean). A grammar change requires review.

`agrees` proves equality on every input after this check. `detects` proves
that all 21 reviewed compiler synchronization tags retain their identities.
`no_omission` and `neutral_safe` connect the full list of classified inputs
to the shared absence proof. The self-host producer now also observes the
final terminator of each emitted and decoded block. Process exit has tag
58 in the compiler and tag 17 in the saved terminator namespace. Both
produce obligation 38. The four-operation saved worker has five rows,
including the neutral return. Its wire bytes are unchanged.

## Runner measurement

The Linux x86-64 application `source/application/psi-sync-runner/build.omg`
produced 6,093 rows across 243 bodies. Of 499 call edges, the closure
algorithm considered edges from the 151 machines it reached. All 32
nonzero rows were accounted for.

| Classification | Rows |
| --- | ---: |
| May-block declarations | 14 |
| Local provider calls | 3 |
| Local completion calls | 9 |
| Bound descriptor calls | 2 |
| Isolated exit | 1 |
| Unbound calls in two unreachable helpers | 3 |

The full image and pre-invocation file were byte-identical across EOF
(exit status 1) and the zero selector followed by `examples/saved.psiterm`
(exit status 0 with the expected 20-byte decoder reply). A separate
ordinary build emitted the same 2,472,158 bytes. Both the fresh and
reloaded maps passed the Lean dispatch check against the installation. The older
6,056-row measurement predates the terminator accounting change in the
interpreter linked into the runner.

## Reproduce

Use a paired Rust Omega binary on Linux x86-64. Run from the proof tree.

```sh
export OMEGA=/path/to/Omega
export PSISYNC_OMEGA_BIN=/path/to/omega
python3 -B verify_soundness.py --synchronization "$OMEGA"
python3 -B verify_soundness.py --psi-corpus "$OMEGA" NEW_DIRECTORY
```

The first command includes fresh and saved execution controls and the
real runner when PSISYNC_OMEGA_BIN is supplied. The second measures every
program and application main file. It builds a sibling build.omg when
available and inspects the resulting artifact without running the guest.
PSISYNC_PUBLISHER can specify a different compatible publisher. Each
compilation and each inspection has a separate time limit of 90 seconds
for samples and 440 seconds for applications. Two sample jobs or one
application job run at a time. The JSONL files retain raw results. The
grouped JSON files report the first obligation and the entire set of
nonzero tags. The coverage.json summary separates the reviewed v6 source
count from the number of neutral maps and groups exact tag combinations. Compilation errors, inspection errors and timeouts stay in
the denominator and never count as absence.

For one retained run, set RUN to the directory printed by `omega run --keep`.

```sh
"$PSISYNC_OMEGA_BIN" psi inspect --artifact "$RUN/program.oterm" > "$RUN/inspection.txt"
python3 -B verify_soundness.py --psi-dispatch "$RUN/inspection.txt" "$RUN/psi.dispatch"
```

## Trust and remaining work

The v6 register remains at three restricted operations, one mandatory
family and eight trust groups. Classifier detection covers 21 of 21
reviewed tags. That figure measures detection only. No ordinary family
is promoted by these diagnostics.

The reporting path relies on the following additional implementation
boundaries. None is a new Lean axiom.

- Rust extraction must cover the executed instructions, implicit calls,
  global state, provider selections and the complete call graph. Lean
  checks closure of the supplied graph. It cannot reconstruct missing edges
  from tag bytes alone.
- Interpreter actions must refine the classified effects. The environment
  permits descriptor I/O to return, terminate or wait externally. It must
  never depend on internal work or reenter the guest.
- The Omega lexer, interpretation of the classifier fragment, complete
  row emission and the correspondence of atomic event fields to actual
  effects require trust. Self-host summaries alone cannot establish that
  a complete list reached the checker.
- A retained file can be replaced. Two executables can have the same
  tag map. A durable admission decision needs exact executable and
  installation identity and a mandatory check before each launch.

Native and Wasm lowering, raw Rust embedding, general self-host execution
and source-to-executable preservation remain outside this result.
