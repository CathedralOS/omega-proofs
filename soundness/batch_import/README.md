# Checking certificates together

On a successful batch, every certificate's own source arena supplies its declarations, bindings, witness and expected theorem. Verus follows those fields into the shared destination arena and through actual signature formation, context checks and final proof checking. A failure identifies the ordinal reached and the proof covers each earlier successful item. [Source-bound batch composition](check.py)

The shared syntax table persists between certificates. The importer reads each handle directly from its certificate’s own source arena and starts a fresh local translation table for that certificate. Only the full ordered declaration list can reuse a previously formed signature. Even when two items reuse the same signature, the shared context driver starts each item with its own universe arity, zero bindings and a fresh inference cache. It then uses that cache across successive binding prefixes and the final witness check.

One Verus module composes the batch frame with foreign term import, declaration formation and the extracted context driver. [Term import](../importing/README.md) · [Declaration formation](../signature/README.md) · [Context driver](../certificate/check.py) It assumes faithful arena operations and primitive sort and typing judgments, including native block formation. The raw batch API checks each theorem claimed in its own certificate. External callers must also establish the intended statements and permitted assumptions.

At Omega `0179159a7`, Verus checked 65 obligations. Four changes check the combined result. They read the certificate in another arena, compare only the lengths of two signatures, replace the expected theorem with the witness, or skip the items in the batch.
