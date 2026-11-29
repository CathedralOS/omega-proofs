import RuntimeSignature

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph

def physicalRows (actual : List DeclarationEntry) (i : Nat) : Option (DeclRow Key) :=
  actual[i]?.map fun d => ⟨d.type,d.body⟩

-- A missing or stale key has no outgoing edge. Every term on a path from a
-- represented root has a successful physical read, by physical_row.
private def edgeRow (read : Reader) (h : Key) := (read h).getD (.variable 0)

def physicalNext (read : Reader) (actual : List DeclarationEntry) :=
  next (edgeRow read) (physicalRows actual)

def keyVertex (ids : List Key) : Vertex (Fin ids.length) → Vertex Key
  | .term h => .term ids[h.val]
  | .declaration i => .declaration i

private def restore (ids : List Key) (r : DeclRow (Fin ids.length)) : DeclRow Key :=
  ⟨ids[r.type.val],r.body.map (fun i => ids[i.val])⟩

private theorem restored_table {actual : List DeclarationEntry} {ds : List (DeclRow (Fin ids.length))}
    (mapped : actual.mapM (numberDecl ids) = some ds) :
    ds.map (restore ids) = actual.map (fun e => (⟨e.type,e.body⟩ : DeclRow Key)) := by
  induction actual generalizing ds with
  | nil => simp at mapped; subst ds; rfl
  | cons e tail ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨r,hr,rs,hs,rfl⟩ := mapped
    obtain ⟨_,_,ty,body⟩ := numberDecl_fields hr
    simp [restore,ty,body,ih hs]

variable {read : Reader} {ids : List Key} {v : View ids}
  {actual : List DeclarationEntry} {ds : List (DeclRow (Fin ids.length))}

private theorem rows_at (decls : projectDeclarations v actual = some ds) (i : Nat) :
    (rows (v.graph ds) i).map (restore ids) = physicalRows actual i := by
  have table := restored_table (projected_declarations decls).1
  simpa [rows,physicalRows,View.graph] using congrArg (fun xs => xs[i]?) table

theorem physical_edges (ok : reindex read ids = some v)
    (decls : projectDeclarations v actual = some ds) (x : Vertex (Fin ids.length)) :
    (next (StoredGraph.get (v.graph ds)) (rows (v.graph ds)) x).map (keyVertex ids) =
      physicalNext read actual (keyVertex ids x) := by
  cases x with
  | term h =>
    have phys := physical_row ok h
    cases eq : v.row h <;>
      simp [physicalNext,keyVertex,next,edgeRow,StoredGraph.get,View.graph,eq,mapRow,phys]
  | declaration i =>
    rw [physicalNext,keyVertex,next,next,← rows_at decls]
    cases hr : rows (v.graph ds) i with
    | none => rfl
    | some r => cases r with | mk h b => cases b <;> rfl

theorem physical_opaque (decls : projectDeclarations v actual = some ds) (i : Nat) :
    opaqueRow (physicalRows actual) i ↔ opaqueRow (rows (v.graph ds)) i := by
  simp only [opaqueRow,← rows_at decls]
  cases hr : rows (v.graph ds) i with
  | none => simp
  | some r => cases r with | mk h b => cases b <;> simp [restore]

-- Project every step of a physical trace back to an edge from its actual
-- predecessor. Repeated keys can have several postorder positions.
theorem lift_key_path (ok : reindex read ids = some v)
    (decls : projectDeclarations v actual = some ds)
    (path : Following (physicalNext read actual) start trail finish)
    (x : Vertex (Fin ids.length)) (atStart : keyVertex ids x = start) :
    ∃ route y, route.map (keyVertex ids) = trail ∧ keyVertex ids y = finish ∧
      Following (next (StoredGraph.get (v.graph ds)) (rows (v.graph ds))) x route y := by
  induction path generalizing x with
  | stop => exact ⟨[],x,rfl,atStart,.stop x⟩
  | step edge _ ih =>
    rw [← atStart,← physical_edges ok decls] at edge
    obtain ⟨child,edge,atChild⟩ := List.mem_map.mp edge
    obtain ⟨route,y,mapped,atEnd,rest⟩ := ih child atChild
    exact ⟨child :: route,y,by simp [atChild,mapped],atEnd,.step edge rest⟩

theorem lower_dense_path (ok : reindex read ids = some v)
    (decls : projectDeclarations v actual = some ds)
    (path : Following (next (StoredGraph.get (v.graph ds)) (rows (v.graph ds))) x route y) :
    Following (physicalNext read actual) (keyVertex ids x) (route.map (keyVertex ids))
      (keyVertex ids y) := by
  induction path with
  | stop => exact .stop _
  | step edge _ ih =>
    exact .step (by rw [← physical_edges ok decls]; exact List.mem_map_of_mem edge) ih

theorem key_declaration_paths (ok : reindex read ids = some v)
    (decls : projectDeclarations v actual = some ds) (roots : List (Vertex (Fin ids.length))) (i : Nat) :
    ByPath (physicalNext read actual) (roots.map (keyVertex ids)) (.declaration i) ↔
      ByPath (next (StoredGraph.get (v.graph ds)) (rows (v.graph ds))) roots (.declaration i) := by
  constructor
  · rintro ⟨_,mem,trail,path⟩
    obtain ⟨x,root,rfl⟩ := List.mem_map.mp mem
    obtain ⟨route,y,_,atEnd,walk⟩ := lift_key_path ok decls path x rfl
    cases y with
    | term => contradiction
    | declaration => cases atEnd; exact ⟨x,root,route,walk⟩
  · rintro ⟨x,mem,route,path⟩
    exact ⟨_,List.mem_map_of_mem mem,_,lower_dense_path ok decls path⟩

def PhysicalReport (read : Reader) (actual : List DeclarationEntry) (starts : List (Vertex Key))
    (found : List Nat) : Prop :=
  ∀ i, i ∈ found ↔ ByPath (physicalNext read actual) starts (.declaration i) ∧ opaqueRow (physicalRows actual) i

theorem completed_physical_report (walk : Omega.Closure.Run (physicalNext read actual) [] starts out) :
    PhysicalReport read actual starts (out.filterMap (onlyOpaque (physicalRows actual))) :=
  completed_report walk

theorem key_report_iff (ok : reindex read ids = some v)
    (decls : projectDeclarations v actual = some ds) (roots : List (Vertex (Fin ids.length))) :
    PhysicalReport read actual (roots.map (keyVertex ids)) found ↔
      Report (StoredGraph.get (v.graph ds)) (rows (v.graph ds)) roots found := by
  unfold PhysicalReport Report
  simp only [key_declaration_paths ok decls,physical_opaque decls]

open CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

theorem authorized_key_result (ok : reindex read ids = some v) (actual : List DeclarationEntry)
    (declarations : projectDeclarations v actual = some ds)
    (wf : GoodSig (signature (v.graph ds))) (h e : Fin ids.length) (I T : Tm 0)
    (inferred : Reads read k (erase I)) (requested : Reads read ids[e.val] (erase T))
    (comparison : Conv (signature (v.graph ds)) I T)
    (q : Request Locals Key) (subject : q.term = ids[h.val]) (atRoot : q.context = ⟨0,.empty⟩)
    (wanted : RecordedRequest v ds limit scopes q)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (fresh : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child)
    (walk : PhysicalReport read actual (heapRoots [] q.term ids[e.val]) found)
    (grants : List Nat) (policy : found.all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read q.term (erase t) ∧
      ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
        ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  rw [subject] at walk
  exact authorized_physical_result ok actual declarations wf h e I T inferred requested comparison
    q subject atRoot wanted past run fresh ((key_report_iff ok declarations (heapRoots [] h e)).mp walk)
    grants policy

#print axioms physical_edges
#print axioms physical_opaque
#print axioms lift_key_path
#print axioms lower_dense_path
#print axioms key_declaration_paths
#print axioms key_report_iff
#print axioms completed_physical_report
#print axioms authorized_key_result
end Omega.Strengthening.Runtime
