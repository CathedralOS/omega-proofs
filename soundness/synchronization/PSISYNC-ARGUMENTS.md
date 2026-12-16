# The Linux x86-64 argument cursor

Two callers may read process arguments concurrently. An occupied cursor
mutex must leave the second call pending. A contention error would break
an otherwise valid program. The host serializes cursor metadata updates
and copies from the immutable argument payload after releasing the guard.

## What has been proved

[PsiArgumentCursor](PsiArgumentCursor.lean) models any number of calls to
one installation, with one cursor table. A caller can wait for the table
or hold it. Each call can have only one of those roles at a time. There is
no lock request, allocation, guest access, or callback from a holder.

* Every acquisition uses a supplied table size, fullness and growth
  capacity. `Table.plan` checks the actual growth decision for that
  snapshot. Progress must hold for every such snapshot, even if another
  caller changed the table between attempts.
* `invariant` proves unique ownership and a bound on protected metadata
  work at every reachable state. A read reserves its byte range and a
  close removes a descriptor in constant work. Opening preserves the
  lowest free descriptor. It can inspect every slot and copy the table
  into preallocated storage. The model counts at most `2 * slots + 1`
  metadata operations per visit, with a finite signed descriptor range.
* `contention` and `no_busy_error` prove that a waiting caller cannot
  step while the table is held and remains queued when other callers
  step. Once a healthy caller acquires the table, it enters its own
  critical section. Poisoning is a separate failure.
* `owner_step` proves that every holder has an enabled step, each of
  its own steps decreases its remaining work, and other callers cannot
  increase it. `no_closed_wait` rules out any nonempty blocked group
  closed under the table owner. No fairness premise is needed.
* `growth` proves that releasing the guard to grow the table decreases
  the remaining retry budget. If another opener wins the race, a new
  allocation requires a strictly larger full table. `read_bounds`
  checks the copied length against the immutable payload and destination.
  For each open descriptor, `read_prefix` proves that any sequence of
  successful reservations consumes exactly the requested prefix up to
  the end of the payload. Copies can finish in a different order.

[PsiArgumentSerial](PsiArgumentSerial.lean) adds the private-table
condition used by a serial invocation. `serial` proves existence of a
step at each unfinished node and finite completion for **all** continuations
of this modeled call, including growth and reacquisition. `dispatch`
relates its outcomes to the existing `(38, 11)` synchronous rule.
This gives no wall-clock bound, starvation guarantee for competing
clients, or termination theorem for a program calling the provider.

## Production boundary

[Omega #18408](https://github.com/CathedralOS/Omega/pull/18408) gives each
installation a private cursor table. The host validates the selected
requirement and ABI. It records a synchronous operation only after its
Linux argument adapter has successfully bound the slot on Linux x86-64.
The guest cannot choose the classification. There is no change to the
serial allowlist, missing-provider refusal, or ARM and native profiles.

[PsiArgumentInstallation](PsiArgumentInstallation.lean) checks the
corresponding SDK and Rust selection blocks, the installation branch and
cursor access sites. It checks the complete ordered lengths and BLAKE3
digests of 18 reviewed files, including the CLI entry, parser, eight
reader files, selected SDK and Rust implementation. Those eight files
make 16 indexed reads. The checker compares the count in each file and
follows the Linux reader through the file adapter, read and close.
The [source check](PsiArgumentCheck.lean) independently mutates the two selectors, changes both together, removes
the bind, changes the target or classification, substitutes a try-lock,
moves allocation inside the guard, drops close and changes cursor math.
The ordinary explicit hosted [workload check](PSISYNC-HOSTED-CLI.md)
runs this review before the host check. The [CLI provider review](PSISYNC-CLI-PROVIDERS.md)
also checks the Linux diagnostic path and can compare each of the
four service programs to a retained launch independently.

The Lean model assumes that Rust implements the reviewed operations,
the table and payload are scoped as described, and mutex, allocation,
buffer and unwind primitives meet their contracts. The guard must be
released on return or unwind. Allocation runs outside the critical
section. Host allocation progress is required for the modeled serial
completion result. Time spent awaiting the scheduler is unconstrained.
The comparison relies on the actual files being read and digest
collision resistance. It does not verify rustc, the allocator, the OS,
or the binary's provenance. The source review cannot grant a provider,
certify an arbitrary image, or transfer this result to the self-host.

## Reproduce

From the Omega checkout run the tests with the pinned mbx.

```sh
mbx test -p terminal-runtime --lib
mbx test -p omega --test prism_runtime_io linux_x64_psi_reads_indexed_arguments_from_the_installed_provider -- --exact
```

From the proof checkout run the theorem and axiom checks, then exercise
the hosted CLI preflight with its actual library. The latter command
still requires the rest of the installation and will refuse an unsupported
host. A positive adapter review supplies no CLI execution credit.

```sh
python3 -B verify_soundness.py --synchronization
OMEGA_LIBRARY_ROOT="$OMEGA/source/library" python3 -B verify_soundness.py --psi-workload "$OMEGA" "$OMEGA_BIN" source/application/main.omg
```
