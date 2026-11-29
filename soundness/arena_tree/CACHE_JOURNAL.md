# Observing the inference cache

The ordinary arena gate runs the same public Rust client against the original kernel and a scratch copy with read-only observation at the cache lookup, suspension and insertion sites. It checks that both runs print identical public rows and results. Each recorded event includes the actual scope, term and result handles, local bindings, suspended inference keys and complete cache contents. For the nested comparison it also records the shared type from the comparison frame. Handles retain both slot and generation.

The validator starts from the empty table at each public entry, reconstructs nested requests and verifies every map transition against the observed map. It checks each child and parent against the physical rows printed by the original client.

| Public request | Behavior checked |
| --- | --- |
| Lambda with a shared domain and body | The body reuses the domain's cached result under one additional binder. Lean verifies the hit against the first write and proves physical typing for the final table. |
| Lambda with an open variable under a nested binder | Lean identifies the three observed writes with the complete table in the existing scope-session proof. This includes the shifted variable type at the actual scope ID. |
| Lambda with an application in its body | The inferred application depends on a comparison. The recorder checks that the comparison's shared type is the requested term, that the carrier's type enters the table and that the application and parent writes follow it. |

A complete public check accepted a named lambda at a dependent function type. Checking its alias against the same type produced the expected type mismatch. The accepted check made six top-level inference calls, including two inside comparison. The rejected check made three, including one inside comparison. Lean checked the exact returned handles and the full cache before and after each call. The three standalone inference examples above also pin the nesting of every lookup. Moving a child to a different parent can preserve every depth count, so the gate checks which parent each lookup belongs to. [Public check observations](check_journal.py) · [Call nesting and scope examples](InferenceDepthExample.lean.in)

The open-variable example records each interner snapshot with the term and complete binder vector that requested it. Lean reads the snapshots in order, checks that old scope IDs retain their edges, and requires every new edge to occur on the active path. Reversing the two snapshots, dropping that path from the child snapshot or duplicating the observations makes the reader refuse. [Physical scope reader](../inference_cache/PhysicalScopeReadback.lean)

Changing a hit's result, exchanging two post-insertion events or deleting the comparison carrier's insertion from its map snapshot must each fail at the corresponding check. The comparison case establishes the observed trace and map transitions. For the shared lambda, Lean also runs the compiled scheduler with the observed binders, pairs both writes with the misses that opened them and proves their typing on the actual tables. Removing the first write makes the subsequent hit impossible. An arbitrary Rust invocation still requires a correspondence proof for its own inference and arena operations.

The public lambda with an application body allocates the comparison carrier, infers its type and stores that result before substituting the argument and allocating the final Pi. Lean recovered the exact final table. Replaying the comparison with its incoming table still returned the expected Pi but lost the carrier entry. This distinguishes an identical theorem result from a faithful replay of the checker. [Application and carrier](ArenaCacheExample.lean.in)

The open-variable example records the constructor and operands on entry to each insertion, the returned handle and each required-binding read during its marked interval. Lean checked twelve allocated rows, all thirteen heap positions, the stale-generation miss and the bound at the time each lookup selected its cache scope. It read the last Pi from the allocation that returned its handle. [Heap reconstruction](SummaryTraceExample.lean.in)

The successful check of the named lambda starts with 18 rows and returns with 24. The observer records every allocation from construction of this arena, the live rows and both summaries at entry and exit, and the heap position and remaining budget at each of the six outer inference calls. Two calls take place inside comparison. Lean matches all six to their cache records and distinguishes the newly allocated comparison types from the types that existed at entry. Lean now reconstructs 34 legal steps of the compiled scheduler and checks them against all 18 recorded cache stamps. It proves the four direct inference calls and the two calls inside comparison have the required types and preserve the recorded tables. The stock receiver also checks the encoded witness against a request built in a separate arena. [Heap and calls](NamedCheckHeap.lean.in) · [Public check replay](NamedCheckReturn.lean.in) · [Receiver grant check](named_check_grant.rs.in)

The registered gate writes the observed trace to `observed-scopes.log` beside the original `public.log`. To replay and mutate the saved logs from the proof repository root, run

```console
python -B -m soundness.arena_tree.cache_journal path/to/observed-scopes.log path/to/public.log
```
