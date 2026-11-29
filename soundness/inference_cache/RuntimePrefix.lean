import RuntimeSignature

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph

variable {read : Reader} {ids : List Key} {v : View ids}

-- Prefixes change only the available declarations. Looking up the same live term
-- or reading the same declaration fields still traverses the original term rows.
private theorem same_declaration (ds es : List (DeclRow (Fin ids.length))) (r : DeclRow (Fin ids.length)) :
    readDecl (v.graph ds) r = readDecl (v.graph es) r := by
  apply Option.ext
  intro d
  rw [decl_exact, decl_exact]
  have get_eq : get (v.graph ds) = get (v.graph es) := by
    funext h
    cases e : v.row h <;> simp [StoredGraph.get,View.graph,e]
  unfold DeclStored
  rw [get_eq]
  cases r.body <;> cases d.body <;> rfl

theorem prefix_signature (v : View ids) (ds : List (DeclRow (Fin ids.length))) (count : Nat) :
    signature (v.graph (ds.take count)) = before (signature (v.graph ds)) count := by
  funext i
  change ((ds.take count)[i]?).bind _ = (if i < count then (ds[i]?).bind _ else none)
  have eq := funext (same_declaration (v := v) (ds.take count) ds)
  rw [eq,List.getElem?_take]
  split <;> rfl

private theorem take_numbered {xs : List α} {ys : List β} (f : α → Option β)
    (mapped : xs.mapM f = some ys) (count : Nat) :
    (xs.take count).mapM f = some (ys.take count) := by
  induction xs generalizing ys count with
  | nil => simp at mapped; simp [mapped]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨y,hit,tail,rest,rfl⟩ := mapped
    cases count <;> simp [List.mapM_cons,hit,ih rest]

theorem project_prefix (packed : projectDeclarations v actual = some ds) (count : Nat) :
    projectDeclarations v (actual.take count) = some (ds.take count) := by
  unfold projectDeclarations at packed ⊢
  cases numbered : actual.mapM (numberDecl ids) <;> simp [numbered] at packed
  obtain ⟨formed,rfl⟩ := packed
  rename_i full
  have all : allRead (v.graph (full.take count)) = true := by
    apply List.all_eq_true.mpr
    intro row mem
    rw [same_declaration (v := v) (full.take count) full row]
    exact List.all_eq_true.mp formed row (List.mem_of_mem_take mem)
  simp [take_numbered _ numbered count,all]

-- Both the inferred type and the compared type refer to the actual result handle.
-- Equal readings at a fixed scope recover one scoped term, even beneath binders.
private theorem read_same {t u : Tm n} (a : Reads read h (erase t)) (b : Reads read h (erase u)) : t = u :=
  Option.some.inj (((scope_exact n _ t).mpr rfl).symm.trans ((scope_exact n _ u).mpr (unique_read a b)))

def CheckedAt (read : Reader) (s : Sig) (h : Key) (T : Tm 0) : Prop :=
  ∃ k A, PhysicalTyping read s ⟨0,.empty⟩ h k ∧ Reads read k (erase A) ∧ Conv s A T

theorem checked_from_result {t : Tm 0} (subject : Reads read h (erase t))
    (checked : CheckedAt read s h T) : Checks s .empty t T := by
  obtain ⟨k,A,⟨u,B,hu,hB,synth⟩,hA,conv⟩ := checked
  cases read_same subject hu
  cases read_same hB hA
  exact ⟨_,synth,conv⟩

theorem checked_handles_from_result (requested : Reads read goal (erase (T : Tm 0)))
    (checked : CheckedAt read sig w T) : CheckedHandles read sig w goal := by
  have copy := checked
  obtain ⟨_,_,⟨t,_,subject,_⟩,_⟩ := copy
  exact ⟨t,T,subject,requested,checked_from_result subject checked⟩

def DeclarationChecks (read : Reader) (s : Sig) (entry : DeclarationEntry) : Prop :=
  (∃ level, CheckedAt read s entry.type (.univ level)) ∧
  ∀ h, entry.body = some h → CheckedHandles read s h entry.type

-- The driver checks each type and optional definition before it appends the row.
-- Its checks therefore use exactly the declarations preceding the current ordinal.
theorem prefix_checks_form_signature (live : reindex read ids = some v)
    (packed : projectDeclarations v actual = some ds)
    (checked : ∀ i entry, actual[i]? = some entry →
      ∃ prefixRows, projectDeclarations v (actual.take i) = some prefixRows ∧
        DeclarationChecks read (signature (v.graph prefixRows)) entry) :
    GoodSig (signature (v.graph ds)) := by
  intro i d hit
  obtain ⟨entry,found,_,_,ty,body⟩ := (signature_readback live actual packed i d).mp hit
  obtain ⟨prefixRows,projection,c⟩ := checked i entry found
  rw [project_prefix packed] at projection
  cases projection
  rw [prefix_signature] at c
  obtain ⟨⟨l,atSort⟩,bodies⟩ := c
  refine ⟨⟨l,checked_from_result ty atSort⟩,?_⟩
  intro b hb
  rw [hb] at body
  cases e : entry.body with
  | none => simp [e] at body
  | some h =>
    simp [e] at body
    obtain ⟨t,T,witness,expected,result⟩ := bodies h e
    cases read_same ty expected
    cases read_same body witness
    exact result

#print axioms prefix_signature
#print axioms project_prefix
#print axioms checked_from_result
#print axioms prefix_checks_form_signature
end Omega.Strengthening.Runtime
