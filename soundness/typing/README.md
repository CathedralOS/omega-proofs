# Leaf type inference

When the pinned Rust kernel returns a type for a leaf, the type meets a separately written rule for that leaf. For example, a variable's type is its stored binding type lifted through exactly the intervening binders. A constant's type comes from the named declaration after substituting the supplied universe levels. The proof concerns normal returns on contexts whose stored type handles represent terms. [Declarative judgment and specifications](leaves.rs.in)

| Leaf | Rule checked on the Rust result |
| --- | --- |
| Dummy | Returns the dummy-term error. |
| Two | Has type `Type(0)`. |
| TwoZero, TwoOne | Both have type `Two`. |
| Empty | Has type `Strict(0)`. |
| Either sort at level `l` | Has type `Type(successor(l))`. Every parameter of `l` must lie in the context's universe telescope. The successor of the largest closed `u32` literal reports overflow. |
| Variable `i` | Looks up slot `depth − 1 − i` and lifts the stored type with cutoff zero by `i + 1`. A missing slot or unrepresentable `u32` distance returns the unbound-variable error with the index and context depth. |
| Constant with universe arguments | Looks up the declaration index, checks its exact arity, checks each actual level against the caller's telescope, and instantiates that declaration's stored type. The verified error order distinguishes an unknown declaration, the wrong number of actuals, and an out-of-scope actual. |

The [checker](check.py) extracts the Rust `infer_leaf_type` body, `Context::lookup`, `binding_position`, signature lookup, sort access and level successor. It includes the complete Rust scope traversal from the [universe parameter check](../binders/check_level.py). The instrumentation annotates the arguments proved in scope after each iteration. It writes the constructor callback to `Option::map` as an equivalent closure so Verus can check its result. It checks both production call sites for leaf inference.

The judgment uses a logical map from arena handles to mathematical terms. Its definitions of lifting and universe substitution recurse under constructors and track how many variables a child binds. Four implementation contracts remain explicit. Insertion must return a handle representing the inserted node, cloning a level must preserve it, shifting must produce the specified cutoff-sensitive lift when it returns, and successful universe instantiation must produce the specified substitution with all required parameters supplied. The proof also uses Verus's standard-library contracts for primitive arithmetic, collections, options and results. It proves neither storage representation for every generational handle nor termination of the two term-remapping operations. The projection models a signature as its ordered declarations and a context as its bindings, universe arity and signature.

The [combined leaf and level proof](../level_substitution/README.md) replaces the standalone clone contract with the verified Rust implementation. It also proves that the operation on a single universe expression agrees with the substitution used in the leaf judgment. That still leaves the traversal of the complete stored declaration type in the term arena.

Run from the repository root with the pinned Verus release used by the [universe proof](../levels/README.md).

```sh
python -B -m soundness.typing.check --verus /path/to/verus
```

At Omega `67cc23a6`, Verus verified 20 obligations. Nine separate mutations failed, including admitting dummy, changing the Boolean or empty type, skipping either universe-scope check, using the wrong variable or declaration, dropping arity checking and instantiating another stored type. The default output directory `.out/typing/` contains the generated Rust source and verifier logs for every run.

The integrated physical proof covers the returned handles for variables over arbitrary represented binder types, either sort at a literal universe level, and constants with no universe arguments naming a monomorphic declaration. A variable selects the actual context slot and the checked physical shift lifts its stored type from cutoff zero by the exact binder distance. Universe inference uses the physical allocator to return the relevant successor sort. Empty universe instantiation returns the declaration's original type handle even when the cached parameter summary is absent and the entire compound type must be walked. At a leaf, any required universe argument is missing and the operation refuses. On a successful walk the original child handles reach every reconstruction frame in order. [Physical leaf rule](physical_leaf.rs.in) · [Empty-argument worklist](monomorphic_walk.rs.in) · [Level mapping](empty_levels.rs.in)

The driver gate checks the compiled lookup, successor, instantiation and result handoffs in the MIR. It compares their operands to the ones used in the physical proof. The public Rust fixture checks a stored dependent function type under newer binders, literal sorts and overflow, and a constant with a compound annotation distinct from the first declaration. Lean derives typing for a fresh writer once the physical result is represented by the corresponding ordinary graph rows. The Verus tree and Lean graph are separate representations. A general correspondence proof for their readback remains open. The Lean ordinary syntax covers relevant universe literals; the physical theorem also covers strict inputs and primitive roots. [MIR evidence](compiled_leaf.py) · [Compiled public fixture](../../receiver/examples/ordinary_leaf_types.rs) · [Writer and cache reuse](../inference_cache/SessionCache.lean)

For a lambda, the allocator proof reads the returned Pi row with the original domain handle and the synthesized body type handle. For a Pi whose two children synthesize literal sorts, the returned sort takes the maximum of their levels and the modality of the codomain. The compiled driver gate follows both continuations from the saved binder through result delivery. It follows the normalization of an existing sort with an empty stack and checks which child handle supplied that sort. The public Rust fixture tests both maximum operand orders, a strict codomain, an older variable under two lambdas and an ill-formed annotation. [Physical result rows](binder_results.rs.in) · [Compiled continuation operands](compiled_binders.py) · [Compiled sort read](compiled_sort_head.py) · [Public fixture](../../receiver/examples/binder_result_handles.rs)

The ordinary Lean calculus covers relevant literal sorts. Its writer theorem recurses over represented Pi, lambda and leaf children in their actual contexts. Sorts first exposed by reduction, symbolic universe maxima, remaining constructors and the connection from arbitrary runtime arenas to the Lean graph still need proofs. [Recursive writer theorem](../inference_cache/BinderWrites.lean)
