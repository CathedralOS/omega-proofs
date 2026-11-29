import RecursiveMethod

namespace Omega.IotaFormation.RecursiveSequence
open Omega.Dependent Omega.Telescope Omega.IotaUnder Omega.Iota.Assembly
open Omega.IotaFormation.Minor Omega.IotaFormation.RecursiveMethod
open Omega.IotaFormation.Transport Omega.IotaFormation.TemplateAgreement
open Omega.IotaFormation.RawInstantiation

-- Slots are listed newest first, like the de Bruijn variable indices.
def slots : {k : Nat} → Args m k → List (Tm m)
  | _,.empty => []
  | _,.snoc xs x => x :: slots xs

private theorem slot_count (xs : Args m k) : (slots xs).length = k := by
  induction xs <;> simp_all [slots]

private def asArgs : (xs : List (Tm m)) → Args m xs.length
  | [] => .empty
  | x::xs => .snoc (asArgs xs) x

private def vector (xs : List (Tm m)) (len : xs.length = k) : Args m k := len ▸ asArgs xs

private theorem asSlots (xs : List (Tm m)) : slots (asArgs xs) = xs := by
  induction xs <;> simp_all [asArgs,slots]

private theorem vector_slots (xs : List (Tm m)) (len : xs.length = k) : slots (vector xs len) = xs := by
  subst k
  exact asSlots xs

private theorem read_slots {g : Globals m} {xs : Args m k} (h : Reads g xs rs) :
    rs.mapM (decode g) = some (slots xs) := by
  induction h <;> simp_all [List.mapM_cons,slots]

private theorem from_reads {g : Globals m} {xs : Args m k} (rs : List Raw)
    (h : rs.mapM (decode g) = some (slots xs)) : Reads g xs rs := by
  induction xs generalizing rs with
  | empty => cases rs with
    | nil => exact .nil
    | cons r rs =>
      cases e : decode g r <;> cases tail : rs.mapM (decode g) <;> simp [List.mapM_cons,e,tail,slots] at h
  | snoc xs x ih => cases rs with
    | nil => simp [slots] at h
    | cons r rs =>
      cases e : decode g r <;> cases tail : rs.mapM (decode g) <;> simp [List.mapM_cons,e,tail,slots] at h
      exact .snoc (ih rs (h.2 ▸ tail)) (h.1 ▸ e)

private theorem reads_drop (g : Globals m) (rs : List Raw) (read : rs.mapM (decode g) = some vs) (k : Nat) :
    (rs.drop k).mapM (decode g) = some (vs.drop k) := by
  induction rs generalizing k vs with
  | nil => cases Option.some.inj read; simp
  | cons r rs ih =>
    cases k with
    | zero => exact read
    | succ k =>
      cases hd : decode g r <;> cases tl : rs.mapM (decode g) <;> simp [List.mapM_cons,hd,tl] at read
      subst vs
      exact ih tl k

private def bindings (s : Sub n m) := (List.finRange n).map s

private theorem extend_bindings (s : Sub n m) (xs : Args m k) :
    bindings (extend s xs) = slots xs ++ bindings s := by
  induction xs with
  | empty => rfl
  | @snoc k xs x ih =>
    change (List.finRange (n+k+1)).map (Fin.cases x (extend s xs)) = _
    rw [List.finRange_succ,List.map_cons,List.map_map]
    exact congrArg (x :: ·) ih

private theorem packed_bindings (v : Packed m n) (xs : Args m k) :
    bindings (v.append xs).lookup = slots xs ++ bindings v.lookup := by
  rw [append_lookup,extend_bindings]

private theorem unique_bindings {f g : Sub n m} (same : bindings f = bindings g) : f = g := by
  funext i
  have atI := congrArg (fun l : List (Tm m) => l[i.val]?) same
  simpa [bindings,List.getElem?_map,List.getElem?_eq_getElem, i.isLt] using atI

private def Origin (live : Globals m) (g : Globals n) : Prop :=
  ∃ ρ : Ren m n, g = moveGlobals ρ live ∧ ∀ i, (ρ i).val = i.val + (n-m)

private theorem move_comp (g : Globals m) (ρ : Ren m n) (τ : Ren n p) :
    moveGlobals τ (moveGlobals ρ g) = moveGlobals (τ ∘ ρ) g := by
  funext d ls
  cases h : g d ls <;> simp [moveGlobals,h,ren_ren]

private theorem ambient_origin (g : Globals m) : Origin g g := by
  refine ⟨id,?_,by simp⟩
  funext d ls
  cases h : g d ls <;> simp [moveGlobals,h]
  rename_i t
  have vars : @ren m m id t = t := by
    clear h g
    have up : ∀ n, upR (@id (Fin n)) = id := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
    induction t <;> simp_all [ren]
  exact vars.symm

private theorem older (g : Globals m) (len : m ≤ n) (orig : Origin g src) (r : Nat) :
    Origin g (below (n:=n) src r) := by
  obtain ⟨ρ,eq,slots⟩ := orig
  induction r with
  | zero => exact ⟨ρ,eq,slots⟩
  | succ r ih =>
    obtain ⟨τ,h,act⟩ := ih
    change Origin g (moveGlobals Fin.succ (below src r))
    rw [h,move_comp]
    refine ⟨_,rfl,fun i => ?_⟩
    change (τ i).val+1 = _
    rw [act]; omega

private theorem equal_origin {g h : Globals n} (first : Origin live g) (second : Origin live h) : g = h := by
  obtain ⟨ρ,rfl,act⟩ := first
  obtain ⟨τ,rfl,other⟩ := second
  have eq : ρ = τ := funext fun i => Fin.ext ((act i).trans (other i).symm)
  rw [eq]

-- Every ordinary field and motive is supplied once. Each recursive record
-- splits this same vector at its own source position.
structure Branch (u m p nm c nf : Nat) where
  live : Globals m
  dummy : Raw
  params : Args m p
  extra : Args m (nm+c)
  fields : Args m nf
  ps : List Raw
  fs : List Raw
  paramRead : Reads live params ps.reverse
  fieldRead : Reads live fields fs.reverse
  Δ : Ctx m
  extraFits : nm+c < 2^32

variable {u m p nm c nf : Nat}
local notation "Batch" => Branch u m p nm c nf

private def Branch.prior (b : Batch) (j : Nat) (ok : j ≤ nf) : Args m j :=
  vector ((slots b.fields).drop (nf-j)) (by simp [slot_count]; omega)
private def Branch.remaining (b : Batch) (j : Nat) (prev : Args m q) : Args m (nf-j+q) :=
  vector (slots prev ++ (slots b.fields).take (nf-j)) (by simp [slot_count]; omega)

private theorem physical_count (b : Batch) : b.fs.length = nf := by
  have counts {k} {a : Args m k} {rs} (h : Reads b.live a rs) : rs.length = k := by
    induction h <;> simp_all
  simpa using counts b.fieldRead

private theorem prefix_reads (b : Batch) (j : Nat) (ok : j ≤ nf) :
    Reads b.live (b.prior j ok) (b.fs.take j).reverse := by
  apply from_reads
  rw [List.reverse_take,physical_count b]
  simpa [Branch.prior,vector_slots] using reads_drop b.live b.fs.reverse (read_slots b.fieldRead) (nf-j)

abbrev Branch.seed (b : Batch) := ((pack b.params).append b.extra).append b.fields
abbrev Branch.seedGlobals (b : Batch) := below (below (below b.live p) (nm+c)) nf

structure FieldInput (b : Batch) (f : RecField) (q : Nat) where
  present : f.position < nf
  binderWidth : f.binders.length+f.position < 2^32
  resultWidth : nf-f.position+q < 2^32
  source : Ctx ((m+p)+f.position)
  valuation : TypedSub u source b.Δ ((pack b.params).append (b.prior f.position (Nat.le_of_lt present))).lookup

def FieldInput.world {b : Batch} {f : RecField} (field : FieldInput b f q) (previous : Args m q) :
    Inputs u m p nm c f.position nf q where
  live := b.live
  dummy := b.dummy
  params := b.params
  motivesAndMethods := b.extra
  priorFields := b.prior f.position (Nat.le_of_lt field.present)
  remainingFieldsAndResults := b.remaining f.position previous
  ps := b.ps
  fs := b.fs.take f.position
  paramRead := b.paramRead
  fieldRead := prefix_reads b f.position (Nat.le_of_lt field.present)
  Γ := field.source
  Δ := b.Δ
  valuation := field.valuation
  inside := Nat.le_of_lt field.present
  widths := ⟨b.extraFits,field.resultWidth⟩

private theorem world_slots {b : Batch} (field : FieldInput b f q) (previous : Args m q) :
    bindings (field.world previous).allArgs.lookup = slots previous ++ bindings b.seed.lookup := by
  simp only [Inputs.allArgs,FieldInput.world,Branch.seed,packed_bindings,
    Branch.prior,Branch.remaining,vector_slots]
  simp [List.append_assoc,← List.append_assoc ((slots b.fields).take (nf-f.position))
    ((slots b.fields).drop (nf-f.position))]

private theorem inserted_origin {live : Globals m} {g : Globals n}
    (previous : Origin live g) (small : m ≤ n) (cutSafe : cut ≤ n-m)
    (ρ : Ren n (n+a)) (act : ∀ i, (ρ i).val = shiftIndex cut a i.val) :
    Origin live (moveGlobals ρ g) := by
  obtain ⟨τ,rfl,slots⟩ := previous
  rw [move_comp]
  refine ⟨_,rfl,fun i => ?_⟩
  change (ρ (τ i)).val = _
  rw [act,slots]
  simp only [shiftIndex]
  split <;> omega

private theorem world_origin {b : Batch} (field : FieldInput b f q) (previous : Args m q) :
    Origin b.live (field.world previous).decl := by
  let j := f.position
  have prior := older b.live (by omega : m ≤ m+p)
    (older b.live (Nat.le_refl _) (ambient_origin b.live) p) j
  have first : Origin b.live (moveGlobals (underN (bump (m+p) (nm+c)) j)
      (below (below b.live p) j)) := by
    obtain ⟨τ,rfl',slots⟩ := prior
    rw [rfl',move_comp]
    refine ⟨_,rfl,fun i => ?_⟩
    change (underN (bump (m+p) (nm+c)) j (τ i)).val = _
    rw [index_insert,slots]
    simp only [shiftIndex]
    split <;> omega
  exact inserted_origin first (by omega) (cut:=0) (Nat.zero_le _) _ (index_insert _ _ 0)

-- This invariant records the actual partial application. Both its substitution
-- and the field-specific world have the same finite sequence of variable values.
private structure Current (b : Batch) (previous : Args m q) (g : Globals n) (s : Sub n m) : Prop where
  large : m ≤ n
  globals : Origin b.live g
  values : bindings s = slots previous ++ bindings b.seed.lookup

private theorem initial (b : Batch) : Current b .empty b.seedGlobals b.seed.lookup := by
  exact ⟨by omega,older _ (by omega) (older _ (by omega) (older _ (Nat.le_refl _) (ambient_origin _) p) (nm+c)) nf,rfl⟩

private theorem Current.advance {b : Batch} {previous : Args m q} {g : Globals n} {s : Sub n m}
    (current : Current b previous g s) (t : Tm m) :
    Current b (.snoc previous t) (weaken g) (Fin.cases t s) := by
  refine ⟨Nat.le_succ_of_le current.large,older _ current.large current.globals 1,?_⟩
  change (List.finRange (n+1)).map (Fin.cases t s) = _
  rw [List.finRange_succ,List.map_cons,List.map_map]
  exact congrArg (t :: ·) current.values

private theorem same_read {live : Globals m} {g : Globals n} {h : Globals k} {s : Sub n m} {v : Sub k m}
    (orig : Origin live g) (other : Origin live h) (values : bindings s = bindings v)
    (ok : decode g raw = some a) : ∃ b, decode h raw = some b ∧ sub v b = sub s a := by
  have size : n=k := by simpa [bindings] using congrArg List.length values
  subst k
  have eq := equal_origin orig other
  cases eq
  cases unique_bindings values
  exact ⟨_,ok,rfl⟩

structure Invocation (b : Batch) where
  layout : Layout
  args : List Raw
  universes : List Level
  levels : Raw → List Level → Except Nat Raw
  params : args.take layout.params = b.ps
  families : layout.mutual = nm

abbrev Invocation.ops {b : Batch} (inv : Invocation b) := ChildTyping.ops inv.levels (under b.dummy)
abbrev Invocation.child {b : Batch} (inv : Invocation b) (f : RecField) :=
  Omega.Iota.Assembly.child inv.ops Raw.global inv.layout inv.args b.fs inv.universes (record f)

private theorem field_present {b : Batch} (field : FieldInput b f q) : f.position < b.fs.length :=
  by rw [physical_count b]; exact field.present

-- Each record carries the local source judgments from the one-child theorem.
-- Only the child actually returned by the compiled reduction extends the history
-- on which the next record's component judgments depend.
def SourceFields {b : Batch} (inv : Invocation b) :
    List RecField → {q : Nat} → Args m q → Prop
  | [],_,_ => True
  | f::rest,_,previous =>
    ∃ (field : FieldInput b f _) (motive : Raw),
      (∀ x ∈ f.indices++f.binders, ∀ z, inv.levels x (inv.universes.take inv.layout.levelArity) = .ok z → z=x) ∧
      OriginalDomains (field.world previous)
        (AtMajor (field.world previous) f
          (prefixTerm inv.ops Raw.global inv.layout inv.args inv.universes f.target)
          (b.fs.get ⟨f.position,field_present field⟩) motive)
        f.binders 0 field.source b.Δ ∧
      ∀ raw t, inv.child f = some raw → decode b.live raw = some t → SourceFields inv rest (.snoc previous t)

def domains (nm c nf q : Nat) (rs : List RecField) :=
  (rs.zipIdx q).map fun (f,i) => (hypothesisDesc nm c nf i f).code

-- Specialize the terminal motive with the actual values, oldest first. Its
-- original syntax is read below each newly supplied recursive binder.
def resultType (g : Globals n) (s : Sub n m) : List (Tm m) → Raw → Option (Tm m)
  | [],body => (decode g body).map (sub s)
  | x::xs,body => resultType (weaken g) (Fin.cases x s) xs body

private theorem consume {b : Batch} (inv : Invocation b) (rs : List RecField) {q : Nat} (previous : Args m q)
    {n : Nat} {T : Tm n} (g : Globals n) (s : Sub n m) (current : Current b previous g s)
    (sources : SourceFields inv rs previous) (actual : rs.mapM inv.child = some hs)
    (read : decode g (Minor.wrap (domains nm c nf q rs) body) = some T)
    (head : HasType u b.Δ fn (sub s T)) :
    ∃ ts C, hs.mapM (decode b.live) = some ts ∧ resultType g s ts body = some C ∧
      HasType u b.Δ (ts.foldl Tm.app fn) C := by
  induction rs generalizing q n fn hs with
  | nil =>
    cases Option.some.inj actual
    change decode g body = some T at read
    exact ⟨[],_,rfl,by simp [resultType,read],head⟩
  | cons f rs ih =>
    obtain ⟨field,motive,fixed,localTypes,more⟩ := sources
    cases first : inv.child f with
    | none => simp [List.mapM_cons,first] at actual
    | some raw =>
      cases rest : rs.mapM inv.child with
      | none => simp [List.mapM_cons,first,rest] at actual
      | some raws =>
        simp [List.mapM_cons,first,rest] at actual
        subst hs
        obtain ⟨A,t,declared,childRead,typed⟩ := reduced_child (field.world previous)
          inv.layout inv.args b.fs inv.universes inv.levels f motive rfl (field_present field)
          field.binderWidth inv.params rfl fixed localTypes first
        change decode b.live raw = some t at childRead
        obtain ⟨A',domain, agrees⟩ := same_read (world_origin field previous) current.globals
          ((world_slots field previous).trans current.values.symm) declared
        change decode g (.pi (hypothesisDesc nm c nf q f).code (Minor.wrap (domains nm c nf (q+1) rs) body)) = _ at read
        cases next : decode (weaken g) (Minor.wrap (domains nm c nf (q+1) rs) body) with
        | none => simp [decode,domain,next] at read
        | some B =>
          simp [decode,domain,next] at read
          subst T
          have applied := HasType.app head (agrees.symm ▸ typed)
          rw [plug_under] at applied
          obtain ⟨ts,C,decoded,result,allTyped⟩ :=
            ih (.snoc previous t) (weaken g) (Fin.cases t s) (current.advance t)
              (more raw t first childRead) rest next applied
          exact ⟨t::ts,C,by simp [List.mapM_cons,childRead,decoded],result,allTyped⟩

private theorem ordered_reads {g : Globals m} {xs : Args m k} {rs : List Raw} (ok : Reads g xs rs) :
    rs.reverse.mapM (decode g) = some (slots xs).reverse := by
  induction ok with
  | nil => rfl
  | snoc _ last ih => simp [List.mapM_append,List.mapM_cons,ih,last,slots]

-- The output is exactly the selected method applied to every constructor
-- field and every returned hypothesis, with its declared motive specialized
-- in that same order. No child output, child typing or scope agreement is
-- an input to the fold.
theorem reduced_method_sequence (b : Batch) (inv : Invocation b) (ctor : Ctor)
    (rules : List (List (Record Raw))) (identityLevels : List Level)
    (within : c < inv.layout.minors) (arity : ctor.fields.length = nf)
    (rule : rules[c]? = some (ctor.recs.map record)) (methodAt : inv.args[inv.layout.params+inv.layout.mutual+c]? = some method)
    (sources : SourceFields inv ctor.recs .empty) {g : Globals n} {s : Sub n m}
    (decl : decode g (generated inv.layout.base inv.layout.mutual inv.layout.params c identityLevels ctor) = some T)
    (methodRead : decode b.live method = some fn) (methodTyped : HasType u b.Δ fn (sub s T))
    (ordinary : FieldPrefix u b.Δ b.seedGlobals b.seed.lookup g s
      (fieldDomains inv.layout.mutual c ctor) (slots b.fields).reverse)
    (success : reduce inv.ops Raw.global inv.layout inv.args b.fs inv.universes rules c = some out) :
    ∃ hs ts C, ctor.recs.mapM inv.child = some hs ∧ hs.mapM (decode b.live) = some ts ∧
      resultType b.seedGlobals b.seed.lookup ts (finalGoal inv.layout.base inv.layout.mutual inv.layout.params c identityLevels ctor).code = some C ∧
      decode b.live out = some (((slots b.fields).reverse ++ ts).foldl Tm.app fn) ∧
      HasType u b.Δ (((slots b.fields).reverse ++ ts).foldl Tm.app fn) C := by
  rw [inv.families] at decl ordinary ⊢
  rw [result_exact _ _ _ _ _ _ _ _ within,rule,methodAt] at success
  change Option.bind ((ctor.recs.map record).mapM (child inv.ops Raw.global inv.layout inv.args b.fs inv.universes)) _ = some out at success
  rw [List.mapM_map] at success
  cases hc : ctor.recs.mapM inv.child with
  | none =>
    change ((ctor.recs.mapM inv.child).bind _) = some out at success
    simp [hc] at success
  | some hs =>
    change ((ctor.recs.mapM inv.child).bind _) = some out at success
    simp [hc] at success
    subst out
    let body := (finalGoal inv.layout.base nm inv.layout.params c identityLevels ctor).code
    have declaration : decode g (Minor.wrap (fieldDomains nm c ctor) (Minor.wrap (domains nm c nf 0 ctor.recs) body)) = some T := by
      rw [generated_exact] at decl
      simpa [methodDesc,binds_code,Description.code,hypotheses,domains,arity,Minor.wrap,
        List.map_map,Function.comp_def,body] using decl
    obtain ⟨B,checked,partialHead⟩ := partial_application ordinary declaration methodTyped
    obtain ⟨ts,C,read,result,typed⟩ := consume inv ctor.recs .empty b.seedGlobals b.seed.lookup (initial b) sources hc checked partialHead
    have fields : b.fs.mapM (decode b.live) = some (slots b.fields).reverse := by
      simpa using ordered_reads b.fieldRead
    refine ⟨hs,ts,C,rfl,read,result,?_,by simpa using typed⟩
    change decode b.live (spine (spine method b.fs) hs) = _
    simpa only [List.foldl_append] using (decode_spine b.live (spine method b.fs) hs (decode_spine b.live method b.fs methodRead fields) read)

-- In the first functional field the index refers to an earlier constructor
-- field. In the next field the index is the argument of its own lambda.
private abbrev named (d : Nat) : Raw := .global d []
private def fieldsExample : List RecField :=
  [⟨0,2,[named 4],[.var 2]⟩,⟨0,3,[named 4],[.var 0]⟩]
private def branchExample (rightFirst : Bool) : Raw :=
  let recHead := spine (Raw.global 3 [.lit 0]) [named 10,named 11,named 12]
  let hypothesis := fun i f => Raw.lam (named 4) (.app (.app recHead i) (.app f (.var 0)))
  let left := hypothesis (named 20) (named 22)
  let right := hypothesis (.var 0) (named 23)
  spine (named 12) ([named 20,named 21,named 22,named 23] ++ if rightFirst then [right,left] else [left,right])

theorem two_fields :
    let result := reduce (ChildTyping.ops (fun t _ => .ok t) (under (named 4))) Raw.global
      ⟨0,0,1,2,0⟩ [named 10,named 11,named 12] [named 20,named 21,named 22,named 23]
      [.lit 0] [[],fieldsExample.map record] 1
    result = some (branchExample false) ∧ result ≠ some (branchExample true) := by
  exact ⟨rfl,fun h => nomatch h⟩

-- The new recursive result supplies index zero; the earlier one is still
-- available under a fresh binder in a dependent codomain.
theorem dependent_result_order :
    let g : Globals 1 := fun _ _ => none
    let a := Tm.var (0 : Fin 1)
    let b := Tm.app a a
    let body := Raw.pi (.var 1) (.app (.var 1) (.var 0))
    let expected := Tm.pi a (.app (wk b) (.var 0))
    resultType g Tm.var [a,b] body = some expected ∧ resultType g Tm.var [b,a] body ≠ some expected := by
  exact ⟨rfl,fun h => nomatch h⟩

#print axioms reduced_method_sequence
#print axioms two_fields
#print axioms dependent_result_order
end Omega.IotaFormation.RecursiveSequence
