import RawInstantiation
import ChildTyping

namespace Omega.IotaFormation.RecursiveMethod
open Omega.Dependent Omega.Telescope Omega.IotaUnder Omega.Iota.Assembly
open Omega.IotaFormation.Minor Omega.IotaFormation.ChildTyping Omega.IotaFormation.Transport
open Omega.IotaFormation.TemplateAgreement Omega.IotaFormation.Specialization
open Omega.IotaFormation.RawInstantiation

structure Inputs (u m p nm c j nf q : Nat) where
  live : Globals m
  dummy : Raw
  params : Args m p
  motivesAndMethods : Args m (nm+c)
  priorFields : Args m j
  remainingFieldsAndResults : Args m (nf-j+q)
  ps : List Raw
  fs : List Raw
  paramRead : Reads live params ps.reverse
  fieldRead : Reads live priorFields fs.reverse
  Γ : Ctx ((m+p)+j)
  Δ : Ctx m
  valuation : TypedSub u Γ Δ ((pack params).append priorFields).lookup
  inside : j ≤ nf
  widths : nm+c < 2^32 ∧ nf-j+q < 2^32

variable {u m p nm c j nf q : Nat}
local notation "W" => Inputs u m p nm c j nf q
abbrev Inputs.values (w : W) := w.ps ++ w.fs
abbrev Inputs.sourceSub (w : W) := ((pack w.params).append w.priorFields).lookup
abbrev Inputs.allArgs (w : W) := (((pack w.params).append w.motivesAndMethods).append w.priorFields).append w.remainingFieldsAndResults
abbrev Inputs.src (w : W) := below (below w.live p) j
abbrev Inputs.decl (w : W) :=
  moveGlobals (bump (((m+p)+(nm+c))+j) (nf-j+q))
    (moveGlobals (underN (bump (m+p) (nm+c)) j) w.src)
abbrev moved (nm c j nf q r : Nat) (t : Raw) :=
  Sites.ih_domain move r j nm c nf q t

def Related (w : W) (r : Nat) (decl actual : Raw) : Prop :=
  ∃ t, decode (below w.decl r) decl = some t ∧
    decode (below w.live r) actual = some (sub (liftSub w.allArgs.lookup r) t)

private theorem template (w : W) (r : Nat) {G : Ctx (((m+p)+j)+r)} {D : Ctx (m+r)}
    (scope : UnderContexts w.Γ w.Δ w.sourceSub r G D) (fits : r+j < 2^32)
    {a A : Tm (((m+p)+j)+r)} (read : decode (below w.src r) t = some a)
    (ty : HasType u G a A) :
    Related w r (moved nm c j nf q r t) (under w.dummy t r w.values) ∧
    decode (below w.live r) (under w.dummy t r w.values) = some (sub (liftSub w.sourceSub r) a) ∧
    HasType u D (sub (liftSub w.sourceSub r) a) (sub (liftSub w.sourceSub r) A) := by
  let marker : ∀ {k}, Tm k := .univ .strict (.lit 0)
  obtain ⟨out,t',v,ran,actual,_,declared,agrees,eq,typed⟩ :=
    generated_child w.live w.dummy marker w.params w.motivesAndMethods w.priorFields w.remainingFieldsAndResults
      w.paramRead w.fieldRead r t read w.inside ⟨fits,w.widths⟩ w.valuation scope ty
  rw [move_depth,move_depth] at declared
  rw [packed_under,Option.some.injEq] at agrees
  rw [← under_eq ran] at actual
  exact ⟨⟨t',declared,agrees ▸ actual⟩,eq ▸ actual,eq ▸ typed⟩

private theorem Related.app (a : Related w r f g) (b : Related w r x y) :
    Related w r (.app f x) (.app g y) := by
  obtain ⟨f',h,k⟩ := a
  obtain ⟨x',h',k'⟩ := b
  exact ⟨.app f' x',by simp [decode,h,h'],by simp [decode,sub,k,k']⟩

inductive RelatedList (w : W) (r : Nat) : List Raw → List Raw → Prop
  | nil : RelatedList w r [] []
  | cons : Related w r a b → RelatedList w r xs ys → RelatedList w r (a::xs) (b::ys)

private theorem related_spine (heads : Related w r f g) (list : RelatedList w r xs ys) :
    Related w r (spine f xs) (spine g ys) := by
  induction list generalizing f g with
  | nil => exact heads
  | cons h _ ih => exact ih (heads.app h)

private theorem related_indices (w : W) (r : Nat) {G : Ctx (((m+p)+j)+r)} {D : Ctx (m+r)}
    (scope : UnderContexts w.Γ w.Δ w.sourceSub r G D) (fits : r+j < 2^32)
    (xs : List Raw) (typed : ∀ t ∈ xs, ∃ a A, decode (below w.src r) t = some a ∧ HasType u G a A) :
    RelatedList w r (xs.map (moved nm c j nf q r)) (xs.map (fun t => under w.dummy t r w.values)) := by
  induction xs with
  | nil => exact .nil
  | cons t xs ih =>
    obtain ⟨a,A,read,ok⟩ := typed t (.head _)
    exact .cons (template w r scope fits read ok).1 (ih fun v hv => typed v (.tail _ hv))

-- Each new domain is checked in its original telescope. The caller context
-- extends with the simultaneous substitution of that source domain.
def OriginalDomains (w : W) (finish : (d : Nat) → Ctx (((m+p)+j)+d) → Ctx (m+d) → Prop) :
    List Raw → (d : Nat) → Ctx (((m+p)+j)+d) → Ctx (m+d) → Prop
  | [], d,G,D => finish d G D
  | t::ts,d,G,D => ∃ a k l, decode (below w.src d) t = some a ∧ HasType u G a (.univ k l) ∧
      OriginalDomains w finish ts (d+1) (.ext G a) (.ext D (sub (liftSub w.sourceSub d) a))

def atDepth (op : Nat → Raw → Raw) (d : Nat) (ds : List Raw) :=
  (ds.zipIdx d).map fun (t,i) => op i t

private theorem binders (w : W) (x : Spines) (goal : Raw) (ds : List Raw) (d : Nat)
    {G : Ctx (((m+p)+j)+d)} {D : Ctx (m+d)} (scope : UnderContexts w.Γ w.Δ w.sourceSub d G D)
    (bound : d+ds.length+j < 2^32)
    (h : OriginalDomains w finish ds d G D)
    (endOk : ∀ r G' D', UnderContexts w.Γ w.Δ w.sourceSub r G' D' →
      finish r G' D' → x.Components u (below w.live r) D' ∧ Related w r goal x.goal) :
    let emitted := atDepth (fun i t => under w.dummy t i w.values) d ds
    let declared := atDepth (moved nm c j nf q) d ds
    Local u (below w.live d) D x emitted ∧ Related w d (wrap declared goal) (wrap emitted x.goal) := by
  induction ds generalizing d with
  | nil => exact endOk d G D scope h
  | cons t ts ih =>
    obtain ⟨a,k,l,read,sort,tail⟩ := h
    have small : d+j < 2^32 := by simp at bound; omega
    obtain ⟨⟨declTy,declRead,same⟩,actual,typed⟩ := template w d scope small read sort
    have reached := ih (d+1) (.snoc scope a) (by simp at bound; omega) tail
    obtain ⟨more,body,declBody,actualBody⟩ := reached
    simp only [atDepth,List.zipIdx_cons,List.map_cons] at more declBody actualBody ⊢
    constructor
    · refine ⟨⟨_,k,l,actual,typed⟩,?_⟩
      intro B hb
      cases Option.some.inj (actual.symm.trans hb)
      exact more
    · unfold Minor.wrap at declBody actualBody
      refine ⟨.pi declTy body,?_,?_⟩
      · change decode _ (.pi _ _) = _
        simp [decode,declRead,show weaken (below w.decl d) = below w.decl (d+1) from rfl,declBody]
      · change decode _ (.pi _ _) = _
        simp [decode,sub,same,show weaken (below w.live d) = below w.live (d+1) from rfl,
          actualBody,liftSub]

private theorem lift_local (s : Sub a b) (r : Nat) (i : Fin r) :
    liftSub s r (localVar a r i) = .var (localVar b r i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases rfl (fun j => ?_) i
    change wk (liftSub s r (localVar a r j)) = _
    rw [ih]
    rfl

private theorem var_list (w : W) (r : Nat) (fits : r < 2^32) :
    RelatedList w r ((List.range r).map (fun i => boundVar (r-1-i))) ((List.range r).reverse.map Raw.var) := by
  have rev : (List.range r).map (r-1-·) = (List.range r).reverse := by
    simpa [List.range_eq_range'] using (@List.reverse_range' 0 r).symm
  rw [← rev,List.map_map]
  generalize heq : List.range r = xs
  have bounded : ∀ i ∈ xs, i < r := fun i h => List.mem_range.mp (heq ▸ h)
  clear heq
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    have hi := bounded i (.head _)
    let v : Fin r := ⟨r-1-i,by omega⟩
    refine .cons ⟨.var (localVar _ r v),?_,?_⟩ (ih fun a ha => bounded a (.tail _ ha))
    · have hw : r-1-i < 2^32 := by omega
      have h : r-1-i < (((m+p)+(nm+c))+j)+(nf-j+q)+r := (localVar _ r v).isLt
      simp [boundVar,word,Nat.mod_eq_of_lt hw,decode,localVar,v,h]
    · change decode _ (.var v.val) = some (liftSub w.allArgs.lookup r (localVar _ r v))
      rw [lift_local]
      have h : v.val < m+r := (localVar m r v).isLt
      simp [decode,h,localVar]

def declaredGoal (nm c j nf q r target : Nat) (xs : List Raw) : Goal :=
  ⟨boundVar (r+q+nf+c+(nm-1-target)),xs.map (fun t => moved nm c j nf q r t),
    boundVar (r+q+(nf-1-j)),(List.range r).map fun i => boundVar (r-1-i)⟩

def runtimeSpines (w : W) (f : RecField) (base field motive : Raw) :=
  spines (under w.dummy) w.values f id base field motive

private theorem decoded_indices (h : RelatedList w r xs ys)
    (read : xs.mapM (decode (below w.decl r)) = some ix) :
    ys.mapM (decode (below w.live r)) = some (ix.map (sub (liftSub w.allArgs.lookup r))) := by
  induction h generalizing ix with
  | nil => cases Option.some.inj read; rfl
  | @cons x y xs ys head _ ih =>
    obtain ⟨a,decl,actual⟩ := head
    cases tail : xs.mapM (decode (below w.decl r)) with
    | none => simp [List.mapM_cons,decl,tail] at read
    | some as =>
      simp [List.mapM_cons,decl,tail] at read
      subst ix
      simp [List.mapM_cons,actual,ih tail]

private theorem declared_indices (h : RelatedList w r xs ys) :
    ∃ ix, xs.mapM (decode (below w.decl r)) = some ix := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | cons head _ ih =>
    obtain ⟨a,read,_⟩ := head
    obtain ⟨is,more⟩ := ih
    exact ⟨a::is,by simp [List.mapM_cons,read,more]⟩

-- The caller checks the three function types against the instantiated indices
-- of the declared method. The reducer's index values and local variables are
-- recovered from the loops and never supplied as separate typing facts.
def Applications (w : W) (r : Nat) (D : Ctx (m+r)) (x : Spines) (indices : List Raw) : Prop :=
  ∀ declared, indices.mapM (decode (below w.decl r)) = some declared →
    ∃ rec recTy mot motTy fld fldTy major B Z k l,
    let ix := declared.map (sub (liftSub w.allArgs.lookup r))
    let vs := (List.finRange r).reverse.map (fun i => Tm.var (localVar m r i))
    decode (below w.live r) x.recursor = some rec ∧ decode (below w.live r) x.motive = some mot ∧
    decode (below w.live r) x.field = some fld ∧
    HasType u D rec recTy ∧ Arguments u D recTy ix (.pi major B) ∧
    HasType u D mot motTy ∧ Arguments u D motTy ix (.pi major Z) ∧
    HasType u D fld fldTy ∧ Arguments u D fldTy vs major ∧
    plug (vs.foldl Tm.app fld) B = .app (ix.foldl Tm.app mot) (vs.foldl Tm.app fld) ∧
    plug (vs.foldl Tm.app fld) Z = .univ k l

-- The method scope identifies its motive and field by de Bruijn slots.
-- The application premises give the target recursor, motive and major types.
-- Each original index is typed before any parameter or field is substituted.
def AtMajor (w : W) (f : RecField) (base field motive : Raw) (r : Nat)
    (G : Ctx (((m+p)+j)+r)) (D : Ctx (m+r)) : Prop :=
  let x := runtimeSpines w f base field motive
  let goal := declaredGoal nm c j nf q r f.target f.indices
  r = f.binders.length ∧ Applications w r D x goal.indices ∧
    Related w r goal.motive x.motive ∧ Related w r goal.majorHead x.field ∧
    ∀ t ∈ f.indices, ∃ a A, decode (below w.src r) t = some a ∧ HasType u G a A

theorem typed_telescope (w : W) (f : RecField) (position : f.position = j)
    (width : f.binders.length+j < 2^32) (base field motive : Raw)
    (sources : OriginalDomains w (AtMajor w f base field motive) f.binders 0 w.Γ w.Δ) :
    let x := runtimeSpines w f base field motive
    let ds := binderDomains (under w.dummy) w.values f id
    ∃ A t, decode w.decl (hypothesisDesc nm c nf q f).code = some A ∧
      decode w.live (LamTel ds x) = some t ∧ HasType u w.Δ t (sub w.allArgs.lookup A) := by
  let x := runtimeSpines w f base field motive
  let goal := declaredGoal nm c j nf q f.binders.length f.target f.indices
  have formed := binders w x goal.code f.binders 0 (.nil) (by omega) sources (by
    intro r G D scope finish
    obtain ⟨e,parts,mot,fld,indices⟩ := finish
    subst r
    have ix := related_indices w _ scope width f.indices indices
    refine ⟨?_,(related_spine mot ix).app (related_spine fld (var_list w _ (by omega)))⟩
    obtain ⟨is,hi⟩ := declared_indices ix
    obtain ⟨rec,rt,mot',mt,fld',ft,major,B,Z,k,l,hr,hm,hf,typed⟩ := parts is hi
    exact ⟨rec,rt,mot',mt,fld',ft,_,_,major,B,Z,k,l,hr,hm,hf,decoded_indices ix hi,variables_decode _,typed⟩)
  obtain ⟨valid,A,declared,expected⟩ := formed
  obtain ⟨t,B,_,_,out,result,typed,_⟩ := telescope_typed _ _ valid
  have eq : B = sub w.allArgs.lookup A := Option.some.inj (result.symm.trans expected)
  refine ⟨A,t,?_,out,eq ▸ typed⟩
  simpa [hypothesisDesc,binds_code,Description.code,List.map_map,Function.comp_def,
    goal,declaredGoal,position,moved,atDepth,Sites.ih_domain,Specialization.move,Sites.wire,word,below] using declared

theorem reduced_child (w : W) (layout : Layout) (args fields : List Raw) (us : List Level)
    (levels : Raw → List Level → Except Nat Raw) (f : RecField) (motive : Raw)
    (whereField : f.position = j) (position : f.position < fields.length)
    (width : f.binders.length+j < 2^32)
    (params : args.take layout.params = w.ps) (prior : fields.take f.position = w.fs)
    (fixed : ∀ x ∈ f.indices++f.binders, ∀ z, levels x (us.take layout.levelArity) = .ok z → z=x)
    (sources : OriginalDomains w (AtMajor w f (prefixTerm (ops levels (under w.dummy)) Raw.global
      layout args us f.target) fields[f.position] motive) f.binders 0 w.Γ w.Δ)
    (success : child (ops levels (under w.dummy)) Raw.global layout args fields us (record f) = some raw) :
    ∃ A t, decode w.decl (hypothesisDesc nm c nf q f).code = some A ∧
      decode w.live raw = some t ∧ HasType u w.Δ t (sub w.allArgs.lookup A) := by
  obtain ⟨ok,leveled,resolved,shape⟩ := child_exact _ _ _ _ _ _ _ (by change f.binders.length < 2^32; omega) success
  let op := ops levels (under w.dummy)
  have idx : f.indices.map (fun x => under w.dummy (leveled x) f.binders.length w.values) =
      f.indices.map (fun x => under w.dummy x f.binders.length w.values) :=
    List.map_congr_left fun x mem => by rw [fixed x (List.mem_append_left _ mem) _ (resolved x (List.mem_append_left _ mem))]
  have ds : f.binders.zipIdx.map (fun (x,i) => under w.dummy (leveled x) i w.values) =
      f.binders.zipIdx.map (fun (x,i) => under w.dummy x i w.values) := by
    apply List.map_congr_left
    intro ⟨x,i⟩ mem
    have h : x ∈ f.binders := by
      have h := List.mem_map_of_mem (f := Prod.fst) mem
      simpa using h
    simp only [fixed x (List.mem_append_right _ h) _ (resolved x (List.mem_append_right _ h))]
  change raw = Omega.IotaHypothesis.canonical op _ fields[f.position] f.binders.length
    (f.indices.map (fun x => under w.dummy (leveled x) f.binders.length (args.take layout.params ++ fields.take f.position)))
    (f.binders.zipIdx.map (fun (x,i) => under w.dummy (leveled x) i (args.take layout.params ++ fields.take f.position))) at shape
  rw [params,prior] at shape
  change raw = Omega.IotaHypothesis.canonical op _ _ _ (f.indices.map (fun x => under w.dummy (leveled x) f.binders.length w.values))
      (f.binders.zipIdx.map (fun (x,i) => under w.dummy (leveled x) i w.values)) at shape
  rw [idx,ds] at shape
  subst raw
  exact typed_telescope w f whereField width _ _ motive sources

-- Checking ordinary field values supplies the substitution of the method
-- prefix. At the recursive field the valuation names every method binder.
inductive FieldPrefix (u : Nat) (Δ : Ctx m) (endGlobals : Globals k) (endSub : Sub k m) :
    {n : Nat} → Globals n → Sub n m → List Raw → List (Tm m) → Prop where
  | done : FieldPrefix u Δ endGlobals endSub endGlobals endSub [] []
  | next : decode g d = some A → HasType u Δ a (sub s A) →
      FieldPrefix u Δ endGlobals endSub (weaken g) (Fin.cases a s) ds xs →
      FieldPrefix u Δ endGlobals endSub g s (d::ds) (a::xs)

private theorem partial_application (args : FieldPrefix u Δ endGlobals endSub g s domains xs)
    (decl : decode g (Minor.wrap domains body) = some T) (typed : HasType u Δ fn (sub s T)) :
    ∃ B, decode endGlobals body = some B ∧ HasType u Δ (xs.foldl Tm.app fn) (sub endSub B) := by
  induction args generalizing fn with
  | done => exact ⟨_,decl,typed⟩
  | @next n g d A a s ds xs domain arg _ ih =>
    change decode _ (.pi d (Minor.wrap ds body)) = _ at decl
    cases h : decode (weaken g) (Minor.wrap ds body) with
    | none => simp [decode,domain,h] at decl
    | some B =>
      simp [decode,domain,h] at decl
      subst T
      have app := HasType.app typed arg
      rw [plug_under] at app
      exact ih h app

-- A branch with one recursive record may have arbitrarily many ordinary
-- fields, indices and local arguments. Its result type comes from the
-- constructor's final motive after all those actual values are supplied.
theorem reduced_method (w : Inputs u m p nm c j nf 0) (layout : Layout) (args fields : List Raw)
    (levels : Raw → List Level → Except Nat Raw) (us identityLevels : List Level)
    (rules : List (List (Record Raw))) (ctor : Ctor) (f : RecField) (motive : Raw)
    (within : c < layout.minors) (familyCount : layout.mutual = nm) (arity : ctor.fields.length = nf)
    (single : ctor.recs = [f]) (rule : rules[c]? = some [record f])
    (methodAt : args[layout.params+layout.mutual+c]? = some method)
    (whereField : f.position = j) (position : f.position < fields.length)
    (width : f.binders.length+j < 2^32)
    (params : args.take layout.params = w.ps) (prior : fields.take f.position = w.fs)
    (fixed : ∀ x ∈ f.indices++f.binders, ∀ z, levels x (us.take layout.levelArity) = .ok z → z=x)
    (sources : OriginalDomains w (AtMajor w f (prefixTerm (ops levels (under w.dummy)) Raw.global
      layout args us f.target) fields[f.position] motive) f.binders 0 w.Γ w.Δ)
    {g : Globals n} {s : Sub n m}
    (methodDecl : decode g (generated layout.base nm layout.params c identityLevels ctor) = some T)
    (methodRead : decode w.live method = some fn) (methodTyped : HasType u w.Δ fn (sub s T))
    (fieldValues : fields.mapM (decode w.live) = some xs)
    (fieldTyping : FieldPrefix u w.Δ w.decl w.allArgs.lookup g s (fieldDomains nm c ctor) xs)
    (success : reduce (ops levels (under w.dummy)) Raw.global layout args fields us rules c = some out) :
    ∃ ih t B, child (ops levels (under w.dummy)) Raw.global layout args fields us (record f) = some ih ∧
      decode w.live ih = some t ∧
      decode (weaken w.decl) (finalGoal layout.base nm layout.params c identityLevels ctor).code = some B ∧
      decode w.live out = some (.app (xs.foldl Tm.app fn) t) ∧
      HasType u w.Δ (.app (xs.foldl Tm.app fn) t) (sub (Fin.cases t w.allArgs.lookup) B) := by
  subst nm
  rw [result_exact _ _ _ _ _ _ _ _ within,rule,methodAt] at success
  cases h : child (ops levels (under w.dummy)) Raw.global layout args fields us (record f) with
  | none => simp [List.mapM_cons,h] at success
  | some ih =>
    obtain ⟨A,t,domain,read,typed⟩ := reduced_child w layout args fields us levels f motive
      whereField position width params prior fixed sources h
    let body := (finalGoal layout.base layout.mutual layout.params c identityLevels ctor).code
    have decl : decode g (Minor.wrap (fieldDomains layout.mutual c ctor) (.pi (hypothesisDesc layout.mutual c nf 0 f).code body)) = some T := by
      rw [generated_exact] at methodDecl
      simpa [methodDesc,binds_code,Description.code,hypotheses,single,arity,Minor.wrap,
        List.map_map,Function.comp_def,body] using methodDecl
    obtain ⟨after,remaining,part⟩ := partial_application fieldTyping decl methodTyped
    cases hb : decode (weaken w.decl) body with
    | none => simp [decode,domain,hb] at remaining
    | some B =>
      simp [decode,domain,hb] at remaining
      subst after
      have applied := HasType.app part typed
      rw [plug_under] at applied
      simp [List.mapM_cons,h] at success
      subst out
      exact ⟨ih,t,B,rfl,read,rfl,by
        change decode w.live (.app (spine method fields) ih) = _
        simp [decode,decode_spine _ _ _ methodRead fieldValues,read],applied⟩

-- Here the binder domain is the parameter. The child's index applies the
-- preceding open field to the local argument. Both positions are visible in
-- the method operand returned by the production-projected reduction.
private def sampleField : RecField := ⟨0,1,[.var 1],[.app (.var 1) (.var 0)]⟩
private abbrev constant (i : Nat) : Raw := .global i []
private def exampleLevels (x : Raw) (_ : List Level) : Except Nat Raw := .ok x
private def branchResult (index : Raw) : Raw :=
  let recHead := spine (Raw.global 2 [.lit 0]) [constant 10,constant 11,constant 12]
  let ih := Raw.lam (constant 10) (.app (.app recHead index) (.app (.var 1) (.var 0)))
  spine (constant 12) [.var 2,.var 0,ih]

theorem open_field_branch :
    let result := reduce (ops exampleLevels (under (constant 20))) Raw.global ⟨0,1,1,1,0⟩
      [constant 10,constant 11,constant 12] [.var 2,.var 0] [.lit 0] [[record sampleField]] 0
    result = some (branchResult (.app (.var 3) (.var 0))) ∧
      result ≠ some (branchResult (.app (.var 2) (.var 0))) := by
  exact ⟨rfl,fun h => nomatch h⟩

#print axioms open_field_branch
#print axioms typed_telescope
#print axioms reduced_child
#print axioms reduced_method
end Omega.IotaFormation.RecursiveMethod
