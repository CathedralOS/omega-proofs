import ReturnSequence
import RuntimeSignature

namespace Omega.Strengthening.Runtime.ReturnRules
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open ReturnSequence

abbrev Child := Nat × Key × Key

def literal (rd : Reader) (h : Key) : Option Nat :=
  match rd h with
  | some (.sort i) => some i
  | _ => none

theorem literal_row {rd : Reader} (hit : literal rd h = some i) :
    rd h = some (.sort i) := by
  unfold literal at hit
  split at hit <;> simp_all

def childSort (rd : Reader) (table : Table Key) (h : Key) (child : Child) : Option Nat :=
  if child.2.1 = h ∧ table (child.1,h) = some child.2.2 then literal rd child.2.2 else none

-- Only a Pi consumes two child returns, in domain then codomain order.
-- A monomorphic name returns the exact type handle stored by its declaration.
def verify (rd : Reader) (entries : List DeclarationEntry) (table : Table Key)
    (h k : Key) (children : List Child) : Bool :=
  match rd h, children with
  | some (.sort i), [] => literal rd k == some (i+1)
  | some (.constant i), [] =>
    match entries[i]? with
    | some e => e.ordinary && e.levelArity == 0 && e.type == k && (rd k).isSome
    | none => false
  | some (.pi d b), [x,y] =>
    match childSort rd table d x, childSort rd table b y with
    | some i, some j => literal rd k == some (max i j)
    | _, _ => false
  | _, _ => false

-- At a return heap we only need to read the types of declarations actually
-- looked up there. The complete signature is decoded against the final heap.
def Declarations (rd : Reader) (entries : List DeclarationEntry) (sig : Sig) : Prop :=
  ∀ i e, entries[i]? = some e → (rd e.type).isSome →
    ∃ d, sig i = some d ∧ Reads rd e.type (erase d.ty)

private theorem lookup_member {cells : List (Key × TermRow Key)} {k : Key} {row : TermRow Key}
    (found : cells.lookup k = some row) : k ∈ cells.map Prod.fst := by
  induction cells with
  | nil => simp at found
  | cons p ps ih =>
    by_cases eq : p.1 = k
    · simp [eq]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using found))

theorem snapshot_declarations {rows : List (Key × TermRow Key)} {later : Reader}
    {localView : View (rows.map Prod.fst)} {ids : List Key} {v : View ids}
    {ds : List (DeclRow (Fin ids.length))} {entries : List DeclarationEntry}
    (snapshot : reindex (fun h => rows.lookup h) (rows.map Prod.fst) = some localView)
    (retain : Reader.Keeps (fun h => rows.lookup h) later)
    (finalView : reindex later ids = some v) (decls : projectDeclarations v entries = some ds) :
    Declarations (fun h => rows.lookup h) entries (signature (v.graph ds)) := by
  intro i e found present
  obtain ⟨d,signed,_,_,ty,_⟩ := physical_declaration finalView decls found
  obtain ⟨r,read⟩ := Option.isSome_iff_exists.mp present
  have member := lookup_member read
  let k : Fin (rows.map Prod.fst).length := ⟨_,List.idxOf_lt_length_iff.mpr member⟩
  have localTree := view_reads snapshot [] k
  have key : (rows.map Prod.fst)[k.val] = e.type := List.getElem_idxOf k.isLt
  rw [key] at localTree
  have same := unique_read (Reader.retain retain localTree) ty
  exact ⟨d,signed,same ▸ localTree⟩

theorem sort_child {rd : Reader} {table : Table Key} {ctx : Locals}
    (prior : ∀ scope a k, table (scope,a) = some k → PhysicalTyping rd sig ctx a k)
    (ok : childSort rd table h child = some i) :
    ∃ a : Tm ctx.depth, Reads rd h (erase a) ∧ Synth sig ctx.ctx a (.univ i) := by
  unfold childSort at ok
  split at ok
  · rename_i selected
    obtain ⟨a,T,read,result,typed⟩ := prior _ _ _ selected.2
    have row := literal_row ok
    have same := unique_read result (Reads.univ row)
    have eq : T = .univ i := Option.some.inj (((scope_exact _ _ T).mpr rfl).symm.trans
      ((scope_exact _ _ (.univ i)).mpr same))
    exact ⟨a,read,eq ▸ typed⟩
  · contradiction

theorem verified {rd : Reader} {sig : Sig} {table : Table Key} {entries : List DeclarationEntry}
    (decls : Declarations rd entries sig) (prior : WellTyped rd sig table)
    (ok : verify rd entries table h k children = true) : Uniform rd sig h k := by
  intro ctx
  unfold verify at ok
  split at ok
  · rename_i i subject
    refine ⟨.univ i,.univ (i+1),.univ subject,?_,.sort⟩
    exact Reads.univ (literal_row (rd:=rd) (h:=k) (i:=i+1) (beq_iff_eq.mp ok))
  · rename_i i subject
    split at ok
    · rename_i e located
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨_,_⟩,key⟩,present⟩ := ok
      obtain ⟨d,found,ty⟩ := decls i e located (key ▸ present)
      refine ⟨.const i,weaken d.ty,.const subject,?_,.const found⟩
      rw [erase_weaken,← key]
      exact ty
    · contradiction
  · rename_i d b x y subject
    split at ok
    · rename_i i j first second
      obtain ⟨A,domain,domainType⟩ := sort_child (ctx:=ctx) (fun s h k seen => prior s h k seen ctx) first
      obtain ⟨B,body,bodyType⟩ := sort_child (ctx:=⟨ctx.depth+1,.ext ctx.ctx A⟩) (fun s h k seen => prior s h k seen _) second
      exact ⟨.pi A B,.univ (max i j),.pi subject domain body,.univ (literal_row (beq_iff_eq.mp ok)),
        .pi domainType .refl bodyType .refl⟩
    · contradiction
  · contradiction

namespace Example
private def key (n : Nat) : Key := ⟨n,1⟩
private def rows : List (Key × TermRow Key) :=
  [(key 1,.sort 0),(key 2,.sort 4),(key 3,.sort 1),(key 4,.sort 5),
   (key 5,.pi (key 1) (key 2)),(key 6,.constant 0),(key 7,.sort 0)]
private def rd : Reader := fun h => rows.lookup h
private def decl : DeclarationEntry := ⟨true,0,key 1,none⟩
private def table : Table Key := fun q =>
  if q = (0,key 1) then some (key 3) else if q = (0,key 2) then some (key 4) else none
private def dom : Child := (0,key 1,key 3)
private def cod : Child := (0,key 2,key 4)

-- The second child has the larger sort. All of the wrong outputs below
-- name live rows, except the explicitly stale generation in the last child.
theorem pi_child_returns :
    verify rd [decl] table (key 5) (key 4) [dom,cod] = true ∧
    verify rd [decl] table (key 5) (key 3) [dom,cod] = false ∧
    verify rd [decl] table (key 5) (key 4) [cod,dom] = false ∧
    verify rd [decl] table (key 5) (key 4) [dom,(1,key 2,key 4)] = false ∧
    verify rd [decl] table (key 5) (key 4) [dom,(0,key 2,⟨4,2⟩)] = false := by decide

-- Two different handles read the same universe. A name must return the
-- handle its declaration records, while literal formation checks the level.
theorem literal_and_name :
    verify rd [decl] table (key 1) (key 3) [] = true ∧
    verify rd [decl] table (key 1) (key 4) [] = false ∧
    verify rd [decl] table (key 6) (key 1) [] = true ∧
    verify rd [decl] table (key 6) (key 7) [] = false ∧
    verify rd [{decl with levelArity := 1}] table (key 6) (key 1) [] = false ∧
    verify rd [] table (key 6) (key 1) [] = false := by decide
end Example

#print axioms Example.pi_child_returns
#print axioms Example.literal_and_name
#print axioms verified
#print axioms snapshot_declarations
end Omega.Strengthening.Runtime.ReturnRules
