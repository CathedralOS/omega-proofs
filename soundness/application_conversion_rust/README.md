# Comparing two applications in Rust

For two application heads `lf la` and `rf ra`, the conversion driver first infers the type of `lf`. It normalizes that inferred type with the original retention policy. If the head is a dependent function type with domain `D`, the kernel compares `la` and `ra` at `D`. A false answer ends the comparison. A true answer schedules a comparison of `lf` and `rf` at the **original inferred type** of `lf`. That comparison's answer becomes the overall answer. If the inferred type normalizes to any other head, the driver returns false without comparing either pair.

The Verus theorem records the precise sequence of child requests and their answers for each successful return, including a false return. All requests preserve the signature, universe arity and ordered local bindings. The proof checks both constructed operand pairs, both shared types, the retention policy, the pending continuation, and the restored scope. The driver may enter with an existing prefix on its pending-frame stack.

The generator extracts the application match arm, both resume arms, request builders, driver scheduling and scope cleanup from pinned Rust. It uses the same full term-tag projection, context access and request constructors as the function-eta proof. The selector retains the order of all match arms and projects the actions for other head pairs to a separate outcome. This theorem starts when the two normalized operands both have application heads. Earlier equality shortcuts and other head pairs have separate proof obligations.

Child inference, weak-head normalization under the supplied retention policy, child comparison decisions and stable arena reads are contracts. A ghost trace records the direct successful operations and treats a completed child conversion as one event. The success theorem covers both Boolean answers. Child errors propagate through Rust's error path, and the theorem leaves the stack and bindings unspecified after an error.

## Run

```text
python -B -m soundness.application_conversion_rust.check --verus PATH_TO_PINNED_VERUS
```

The integration entry is `check(verus, compiler, out)`. The runner records the generated Verus input and output for the production projection and each mutated source case. The controls change the chosen function, operand order, argument domain, original function type, normalized head, retention, continuation, refusal, or saved scope.
