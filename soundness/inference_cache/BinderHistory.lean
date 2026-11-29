import RecursiveInference

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry} {v : View ids}
    {ds : List (DeclRow (Fin ids.length))} {ops : Operations σ} {child : Child ids.length σ}
    {G : σ → Prop}

private abbrev native (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations σ) (child : Child ids.length σ) :=
  RecursiveBinder.operations ids read pre ops.heads (allocate ops) child

private abbrev ChildHistory (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (G : σ → Prop) (child : Child ids.length σ) :=
  ∀ {xs h s k last ctx}, readBindings (v.graph ds) xs = some ctx → G s.2 →
    child xs h s = some (k,last) → Observation read v pre ds xs h k ∧ G last.2

private abbrev HeadHistory (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations σ) (G : σ → Prop) :=
  ∀ {x budget s h left after}, G s →
    HeadMachine.normalizeFinite ids read pre ops.heads x budget s = some (h,left,after) → G after

private abbrev AllocHistory (ops : Operations σ) (G : σ → Prop) :=
  ∀ {row s k after}, G s → allocate ops row s = some (k,after) → G after

private theorem atChild (children : ChildHistory read v pre ds G child)
    (bound : readBindings (v.graph ds) xs = some ctx) {s : Nat × σ} (good : G s.2)
    (ok : (native read ids pre ops child).infer xs h (some s) = .ok k final) :
    ∃ last : Nat × σ, final = some last ∧ Observation read v pre ds xs h k ∧ G last.2 := by
  conv at ok => lhs; whnf
  cases c : child xs h s with
  | none => rw [c] at ok; cases ok
  | some pair =>
    obtain ⟨out,after⟩ := pair
    rw [c] at ok
    cases ok
    exact ⟨_,rfl,children bound good c⟩

private theorem atSort (effect : HeadMachine.PrimitiveReads read ops.heads)
    (heads : HeadHistory read ids pre ops G) {s : Nat × σ} (good : G s.2)
    (ok : (native read ids pre ops child).expose xs h x (some s) = .ok i final) :
    ∃ after : Nat × σ, final = some after ∧ G after.2 ∧
      Nonempty (PhysicalBinderWrites.SortReturn read ids pre x i) := by
  obtain ⟨budget,heap⟩ := s
  change BinderExecution.expose ids read pre ops.heads () (fun _ _ => ()) xs h x (some (budget,heap)) = .ok i final at ok
  have sort := BinderExecution.head_agrees (hs:=xs) (h:=h) (start:=some (budget,heap))
    (failed:=()) (notSort:=fun _ _ => ()) effect ok
  cases exposed : HeadMachine.normalizeFinite ids read pre ops.heads x budget heap with
  | none => simp [BinderExecution.expose,exposed] at ok
  | some result =>
    obtain ⟨hd,left,after⟩ := result
    cases row : read hd with
    | none => simp [BinderExecution.expose,exposed,row] at ok
    | some r =>
      cases r <;> simp [BinderExecution.expose,exposed,row] at ok
      exact ⟨_,ok.2.symm,heads good exposed,sort⟩

private theorem atAllocation (facts : Effects read v pre ds ops)
    (allocations : AllocHistory ops G) {s last : Nat × σ} (good : G s.2)
    (ok : (native read ids pre ops child).allocate row (some s) = (k,some last)) :
    read k = some row ∧ G last.2 := by
  obtain ⟨budget,heap⟩ := s
  cases allocated : allocate ops row heap with
  | none => simp [native,RecursiveBinder.operations,allocated] at ok
  | some result =>
    obtain ⟨key,after⟩ := result
    simp [native,RecursiveBinder.operations,allocated] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨?_,allocations good allocated⟩
    cases row <;> simp only [allocate] at allocated
    all_goals first | exact (facts.leaves.inserted allocated).2 | exact facts.inserted allocated | contradiction

-- A well-typed annotation admits the exact stack used by the next inference.
private theorem bodyScope (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (bound : readBindings (v.graph ds) hs = some ctx) (a : Fin ids.length)
    (domain : Observation read v pre ds hs ids[a.val] x) :
    ∃ inside, readBindings (v.graph ds) (hs ++ [a]) = some inside := by
  obtain ⟨A,_,src,_,_⟩ := OrdinaryInference.typed live packed domain bound
  rw [read_bindings_snoc,bound]
  simp [(physical_readback live ds a A).mp src]

private theorem finish (isPi : Bool) (a : Fin ids.length)
    (row : read h = some (if isPi then .pi ids[a.val] b else .lambda ids[a.val] b))
    (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds) (facts : Effects read v pre ds ops)
    (children : ChildHistory read v pre ds G child) (heads : HeadHistory read ids pre ops G)
    (allocations : AllocHistory ops G) (bound : readBindings (v.graph ds) hs = some ctx)
    {s last : Nat × σ} (initial : G s.2)
    (ok : (if isPi then BinderProgram.pi else BinderProgram.lambda) ids (native read ids pre ops child) a b
      ⟨hs,some s⟩ = .ok k ⟨after,some last⟩) :
    Observation read v pre ds hs h k ∧ G last.2 := by
  let n := native read ids pre ops child
  change (if isPi then BinderProgram.pi else BinderProgram.lambda) ids n a b ⟨hs,some s⟩ = .ok k ⟨after,some last⟩ at ok
  cases d : n.infer hs ids[a.val] (some s) with
  | error =>
    cases isPi <;> simp [BinderProgram.pi,BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,
      BinderProgram.liftWorld,d] at ok
  | ok x s1 =>
    obtain ⟨w1,rfl,ax,g1⟩ := atChild children bound initial d
    obtain ⟨inside,under⟩ := bodyScope live packed bound a ax
    cases f : n.expose hs ids[a.val] x (some w1) with
    | error =>
      cases isPi <;> simp [BinderProgram.pi,BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,
        BinderProgram.sort,BinderProgram.liftWorld,d,f] at ok
    | ok i s2 =>
      obtain ⟨w2,rfl,g2,⟨first⟩⟩ := atSort facts.heads heads g1 f
      cases c : n.infer (hs ++ [a]) b (some w2) with
      | error =>
        cases isPi <;> simp [BinderProgram.pi,BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,
          BinderProgram.sort,BinderProgram.liftWorld,BinderProgram.depth,BinderProgram.push,d,f,c] at ok
      | ok y s3 =>
        obtain ⟨w3,rfl,by',g3⟩ := atChild children under g2 c
        cases isPi with
        | false =>
          simp [BinderProgram.lambda,bind,EStateM.bind,BinderProgram.child,BinderProgram.sort,BinderProgram.liftWorld,
            BinderProgram.depth,BinderProgram.push,BinderProgram.restore,BinderProgram.insert,d,f,c] at ok
          have allocated : n.allocate (.pi ids[a.val] y) (some w3) = (k,some last) := Prod.ext ok.1 ok.2.2
          obtain ⟨out,done⟩ := atAllocation facts allocations g3 allocated
          exact ⟨.lambda a row ax first by' out,done⟩
        | true =>
          cases g : n.expose (hs ++ [a]) b y (some w3) with
          | error =>
            simp [BinderProgram.pi,bind,EStateM.bind,BinderProgram.child,BinderProgram.sort,BinderProgram.liftWorld,
              BinderProgram.depth,BinderProgram.push,d,f,c,g] at ok
          | ok j s4 =>
            obtain ⟨w4,rfl,g4,⟨second⟩⟩ := atSort facts.heads heads g3 g
            simp [BinderProgram.pi,bind,EStateM.bind,BinderProgram.child,BinderProgram.sort,BinderProgram.liftWorld,
              BinderProgram.depth,BinderProgram.push,BinderProgram.restore,BinderProgram.insert,d,f,c,g] at ok
            have allocated : n.allocate (.sort (max i j)) (some w4) = (k,some last) := Prod.ext ok.1 ok.2.2
            obtain ⟨out,done⟩ := atAllocation facts allocations g4 allocated
            exact ⟨.pi a row ax first by' second out,done⟩

-- Only children that the compiled continuation actually calls need a valid
-- context and a valid incoming world. The first child's typing establishes
-- the pushed context; its final world feeds the domain sort, then the body.
theorem binder_history (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (facts : Effects read v pre ds ops)
    (children : ∀ {xs h s k last ctx}, readBindings (v.graph ds) xs = some ctx → G s.2 →
      child xs h s = some (k,last) → Observation read v pre ds xs h k ∧ G last.2)
    (heads : ∀ {x budget s hd left z}, G s →
      HeadMachine.normalizeFinite ids read pre ops.heads x budget s = some (hd,left,z) → G z)
    (allocations : ∀ {row s k z}, G s → allocate ops row s = some (k,z) → G z)
    (bound : readBindings (v.graph ds) hs = some ctx) {s last : Nat × σ} (initial : G s.2)
    (done : RecursiveBinder.runAt ids read pre ops.heads (allocate ops) child hs h s = some (k,last)) :
    Observation read v pre ds hs h k ∧ G last.2 := by
  unfold RecursiveBinder.runAt at done
  cases ran : BinderProgram.run ids read (native read ids pre ops child) h ⟨hs,some s⟩ with
  | none => simp [native] at ran; simp [ran] at done
  | some res =>
    dsimp only [native] at ran
    rw [ran] at done
    cases res with
    | error => cases done
    | ok out frame =>
      obtain ⟨after,state⟩ := frame
      cases state with
      | none => cases done
      | some z =>
        have same : some (out,z) = some (k,last) := done
        cases same
        cases row : read h with
        | none => simp [BinderProgram.run,row] at ran
        | some r =>
          cases r with
          | pi a b =>
            cases idx : rank ids a with
            | none => simp [BinderProgram.run,row,idx] at ran
            | some j =>
              have key := rank_sound idx
              simp [BinderProgram.run,row,idx] at ran
              exact finish true j (key.symm ▸ row) live packed facts children heads allocations bound initial ran
          | lambda a b =>
            cases idx : rank ids a with
            | none => simp [BinderProgram.run,row,idx] at ran
            | some j =>
              have key := rank_sound idx
              simp [BinderProgram.run,row,idx] at ran
              exact finish false j (key.symm ▸ row) live packed facts children heads allocations bound initial ran
          | «variable» | constant | sort | apply => simp [BinderProgram.run,row] at ran

#print axioms binder_history
end Omega.Strengthening.Runtime.RecursiveInference
