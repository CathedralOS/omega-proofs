# Checking certificates together

On a successful batch, every certificate's own source arena supplies its declarations, bindings, witness and expected theorem. Verus follows those fields into the shared destination arena and through actual signature formation, context checks and final proof checking. A failure identifies the ordinal reached and the proof covers each earlier successful item. [Source-bound batch composition](check.py)

The shared syntax table persists between certificates. Each input gets a fresh handle translation within the import. Only the full ordered declaration list can reuse a previously formed signature. Local bindings and universe arity belong to the current item even when two items reuse that signature.

The proof combines the existing batch frame with the [term import](../importing/README.md) and [declaration formation](../signature/README.md) models in one Verus module. It assumes faithful arena operations and primitive sort and typing judgments, including native block formation. The raw batch API checks each theorem claimed in its own certificate. External callers must also establish the intended statements and permitted assumptions.

Four changes check the combined result. They read the certificate in another arena, compare only the lengths of two signatures, replace the expected theorem with the witness, or skip the items in the batch.
