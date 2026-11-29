import RuntimeHeadBound
import SessionBindings

namespace Omega.Strengthening.Runtime.PhysicalBinderWrites
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open HeadMachine

variable {read : Reader} {ids : List Key} {v : View ids} {ds : List (DeclRow (Fin ids.length))}
  {actual : List DeclarationEntry} {ctx inside : Locals}

-- Each continuation passes the inferred child handle into inferred_sort.
-- Its level belongs to the row returned by normalization in the caller's arena.
structure SortReturn (read : Reader) (ids : List Key) (actual : List DeclarationEntry)
    (inferred : Key) (level : Nat) where
  State : Type
  ops : Operations State
  primitives : PrimitiveReads read ops
  budget : Nat
  initial : State
  head : Key
  left : Nat
  final : State
  returned : normalizeFinite ids read actual ops inferred budget initial = some (head,left,final)
  row : read head = some (.sort level)

private theorem reduces (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (result : SortReturn read ids actual inferred level) {T : Tm n} (source : Reads read inferred (erase T)) :
    Steps (signature (v.graph ds)) T (.univ level) := by
  obtain ⟨u,head,steps⟩ := HeadReduction.returns_steps live packed
    (finite_returned result.primitives result.returned) source
  have same : u = .univ level := Option.some.inj
    (((scope_exact _ _ _).mpr rfl).symm.trans
      ((scope_exact _ _ _).mpr (unique_read head (Reads.univ result.row))))
  exact same ▸ steps

-- The scheduler pushes the original annotation handle before it runs the body.
-- Reading the extended physical stack determines the child's context.
private theorem pushed (live : reindex read ids = some v)
    {hs : List (Fin ids.length)} {a : Fin ids.length} {A : Tm ctx.depth}
    (outer : readBindings (v.graph ds) hs = some ctx)
    (inner : readBindings (v.graph ds) (hs ++ [a]) = some inside)
    (source : Reads read ids[a.val] (erase A)) : inside = ⟨_,.ext ctx.ctx A⟩ := by
  rw [read_bindings_snoc,outer] at inner
  simpa [(physical_readback live ds a A).mp source] using inner.symm

theorem pi_write (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    {hs : List (Fin ids.length)} {a : Fin ids.length}
    (outer : readBindings (v.graph ds) hs = some ctx)
    (inner : readBindings (v.graph ds) (hs ++ [a]) = some inside)
    (row : read h = some (.pi ids[a.val] b))
    (domain : PhysicalTyping read (signature (v.graph ds)) ctx ids[a.val] x)
    (first : SortReturn read ids actual x i)
    (body : PhysicalTyping read (signature (v.graph ds)) inside b y)
    (second : SortReturn read ids actual y j)
    (result : read k = some (.sort (max i j))) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k := by
  obtain ⟨A,X,ra,rx,ax⟩ := domain
  obtain rfl := pushed live outer inner ra
  obtain ⟨B,Y,rb,ry,by'⟩ := body
  exact ⟨.pi A B,.univ (max i j),.pi row ra rb,.univ result,
    .pi ax (reduces live packed first rx) by' (reduces live packed second ry)⟩

theorem lambda_write (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    {hs : List (Fin ids.length)} {a : Fin ids.length}
    (outer : readBindings (v.graph ds) hs = some ctx)
    (inner : readBindings (v.graph ds) (hs ++ [a]) = some inside)
    (row : read h = some (.lambda ids[a.val] b))
    (domain : PhysicalTyping read (signature (v.graph ds)) ctx ids[a.val] x)
    (first : SortReturn read ids actual x i)
    (body : PhysicalTyping read (signature (v.graph ds)) inside b y)
    (result : read k = some (.pi ids[a.val] y)) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k := by
  obtain ⟨A,X,ra,rx,ax⟩ := domain
  obtain rfl := pushed live outer inner ra
  obtain ⟨t,B,rt,rb,tb⟩ := body
  exact ⟨.lam A t,.pi A B,.lam row ra rt,.pi result ra rb,.lam ax (reduces live packed first rx) tb⟩

structure Children (read : Reader) (v : View ids) (actual : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (ctx : Locals) (a b : Key) where
  bindings : List (Fin ids.length)
  domainIndex : Fin ids.length
  domainKey : ids[domainIndex.val] = a
  bodyContext : Locals
  outer : readBindings (v.graph ds) bindings = some ctx
  inner : readBindings (v.graph ds) (bindings ++ [domainIndex]) = some bodyContext
  domainType : Key
  bodyType : Key
  domainLevel : Nat
  domain : PhysicalTyping read (signature (v.graph ds)) ctx a domainType
  sort : SortReturn read ids actual domainType domainLevel
  body : PhysicalTyping read (signature (v.graph ds)) bodyContext b bodyType

-- Select the local writer from the physical subject. A Pi or lambda must
-- supply the completed children and the allocated row even on a cache miss.
def Fresh (read : Reader) (v : View ids) (actual : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (w : Write Locals Key) : Prop :=
  w.child ∈ ids ∧ match read w.request.term with
    | some (.pi a b) => ∃ ch : Children read v actual ds w.request.context a b,
      ∃ j, Nonempty (SortReturn read ids actual ch.bodyType j) ∧ read w.child = some (.sort (max ch.domainLevel j))
    | some (.lambda a b) => ∃ ch : Children read v actual ds w.request.context a b,
      read w.child = some (.pi a ch.bodyType)
    | _ => PhysicalTyping read (signature (v.graph ds)) w.request.context w.request.term w.child

theorem recorded (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (w : Write Locals Key) (fresh : Fresh read v actual ds w) :
    RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child := by
  obtain ⟨mem,evidence⟩ := fresh
  refine ⟨mem,?_⟩
  split at evidence
  · rename_i a b row
    obtain ⟨ch,j,⟨second⟩,result⟩ := evidence
    exact pi_write live packed ch.outer ch.inner (ch.domainKey.symm ▸ row)
      (ch.domainKey.symm ▸ ch.domain) ch.sort ch.body second result
  · rename_i a b row
    obtain ⟨ch,result⟩ := evidence
    exact lambda_write live packed ch.outer ch.inner (ch.domainKey.symm ▸ row)
      (ch.domainKey.symm ▸ ch.domain) ch.sort ch.body (ch.domainKey.symm ▸ result)
  · exact evidence

open Omega.DriverFlow.Compiled in
theorem cached_result (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (wanted : RecordedRequest v ds limit scopes q)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧ Fresh read v actual ds w) :
    PhysicalTyping read (signature (v.graph ds)) q.context q.term k := by
  apply arena_handle_return live past wanted run
  intro w hw
  obtain ⟨request,fresh⟩ := writes w hw
  exact ⟨request,recorded live packed w fresh⟩

#print axioms recorded
#print axioms cached_result
#print axioms pi_write
#print axioms lambda_write
end Omega.Strengthening.Runtime.PhysicalBinderWrites
