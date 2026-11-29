import RuntimePrefix
import ApplicationWrites

namespace Omega.Strengthening.Runtime.HeadReduction
open ArenaGrants StoredGraph

variable {read : Reader} {ids : List Key} {v : View ids}

-- Empty universe instantiation does not change the ordinary tree. A physical
-- remap may return the input handle or rebuild a row with remapped children.
inductive LevelCopy (read : Reader) : Key → Key → Prop where
  | same : LevelCopy read h h
  | var : read h = some (.variable i) → read out = some (.variable i) → LevelCopy read h out
  | const : read h = some (.constant i) → read out = some (.constant i) → LevelCopy read h out
  | sort : read h = some (.sort l) → read out = some (.sort l) → LevelCopy read h out
  | pi : read h = some (.pi a b) → read out = some (.pi x y) →
      LevelCopy read a x → LevelCopy read b y → LevelCopy read h out
  | lam : read h = some (.lambda a b) → read out = some (.lambda x y) →
      LevelCopy read a x → LevelCopy read b y → LevelCopy read h out
  | app : read h = some (.apply a b) → read out = some (.apply x y) →
      LevelCopy read a x → LevelCopy read b y → LevelCopy read h out

theorem LevelCopy.preserves (copy : LevelCopy read h out) (src : Reads read h tree) : Reads read out tree := by
  induction copy generalizing tree with
  | same => exact src
  | var l r | const l r | sort l r =>
    cases src <;> simp_all <;> first | exact .var r | exact .const r | exact .univ r
  | pi l r _ _ i j | lam l r _ _ i j | app l r _ _ i j =>
    cases src <;> simp_all <;> first | exact .pi r (i ‹_›) (j ‹_›) | exact .lam r (i ‹_›) (j ‹_›) | exact .app r (i ‹_›) (j ‹_›)

inductive Mode | descend | unwind
structure State where
  phase : Mode
  focus : Key
  parents : List Key

-- A constant without a body is neutral for this ordinary, unretained path.
-- A missing declaration or a failed remap yields no successful trace.
inductive Idle (read : Reader) (declarations : List DeclarationEntry) : Key → Prop where
  | variable : read h = some (.variable i) → Idle read declarations h
  | sort : read h = some (.sort l) → Idle read declarations h
  | pi : read h = some (.pi a b) → Idle read declarations h
  | lambda : read h = some (.lambda a b) → Idle read declarations h
  | opaque : read h = some (.constant i) → declarations[i]? = some e → e.body = none → Idle read declarations h

-- Frames are listed innermost first. Slot zero is the only focused child
-- for an ordinary application. Rebuilding reads the argument from the saved
-- parent and beta restarts descent with all older frames still pending.
inductive Move (read : Reader) (declarations : List DeclarationEntry) : State → State → Prop where
  | down : read parent = some (.apply f arg) →
      Move read declarations ⟨.descend,parent,stack⟩ ⟨.descend,f,parent::stack⟩
  | stop : Idle read declarations h → Move read declarations ⟨.descend,h,stack⟩ ⟨.unwind,h,stack⟩
  | delta : read h = some (.constant i) → declarations[i]? = some e → e.body = some body →
      LevelCopy read body out → Move read declarations ⟨.descend,h,stack⟩ ⟨.descend,out,stack⟩
  | beta : read parent = some (.apply old arg) → read focus = some (.lambda a body) →
      PhysicalReplace read body arg out → Move read declarations ⟨.unwind,focus,parent::stack⟩ ⟨.descend,out,stack⟩
  | reuse : read parent = some (.apply focus arg) → (∀ a b, read focus ≠ some (.lambda a b)) →
      Move read declarations ⟨.unwind,focus,parent::stack⟩ ⟨.unwind,parent,stack⟩
  | rebuild : read parent = some (.apply old arg) → old ≠ focus → (∀ a b, read focus ≠ some (.lambda a b)) →
      read out = some (.apply focus arg) →
      Move read declarations ⟨.unwind,focus,parent::stack⟩ ⟨.unwind,out,stack⟩

inductive Trace (read : Reader) (decls : List DeclarationEntry) : State → State → Prop where
  | done : Trace read decls q q
  | cons : Move read decls p q → Trace read decls q r → Trace read decls p r

abbrev Returned (read : Reader) (decls : List DeclarationEntry) (term head : Key) :=
  Trace read decls ⟨.descend,term,[]⟩ ⟨.unwind,head,[]⟩

-- A pending application does not need a newly allocated parent on every
-- head step. Its original row supplies the argument throughout that step.
private inductive Spine (read : Reader) : List Key → Tm n → Tm n → Prop where
  | empty : Spine read [] t t
  | push : read owner = some (.apply old arg) → Reads read arg (erase x) →
      Spine read tail (.app f x) full → Spine read (owner::tail) f full

private theorem Spine.contract (p : Spine read stack f full) (r : Step s f g) :
    ∃ after, Spine read stack g after ∧ Step s full after := by
  induction p with
  | empty => exact ⟨_,.empty,r⟩
  | push owner x _ ih => obtain ⟨a,b,c⟩ := ih (.appL r); exact ⟨a,.push owner x b,c⟩

private def Represents (read : Reader) (q : State) (t : Tm n) :=
  ∃ f, Reads read q.focus (erase f) ∧ Spine read q.parents f t

private theorem app_parts (src : Reads read h (erase t)) (row : read h = some (.apply fn arg)) :
    ∃ f x, t = .app f x ∧ Reads read fn (erase f) ∧ Reads read arg (erase x) := by
  cases t <;> cases src <;> simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,‹_›,‹_›⟩

private theorem lam_parts (src : Reads read h (erase t)) (row : read h = some (.lambda dom body)) :
    ∃ A b, t = .lam A b ∧ Reads read dom (erase A) ∧ Reads read body (erase b) := by
  cases t <;> cases src <;> simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,‹_›,‹_›⟩

private theorem keep_tree (start : Reads read h (erase t)) (copy : Reads read h (erase u)) : t = u :=
  Option.some.inj (((scope_exact _ _ _).mpr rfl).symm.trans ((scope_exact _ _ _).mpr (unique_read start copy)))

private theorem move_steps (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (m : Move read actual p q) (src : Represents read p t) :
    ∃ u, Represents read q u ∧ Steps (signature (v.graph ds)) t u := by
  obtain ⟨focus,h,frames⟩ := src
  cases m with
  | down row =>
    obtain ⟨f,x,rfl,rf,rx⟩ := app_parts h row
    exact ⟨_,⟨_,rf,.push row rx frames⟩,.refl⟩
  | stop => exact ⟨_,⟨_,h,frames⟩,.refl⟩
  | @delta key i e body out stack row hit defn copied =>
    have isConst : focus = .const i := keep_tree h (.const row)
    subst focus
    obtain ⟨d,decl,_,_,_,readsBody⟩ := Runtime.physical_declaration live packed hit
    rw [defn] at readsBody
    cases de : d.body with
    | none => simp [de] at readsBody
    | some b =>
      simp [de] at readsBody
      have same := copied.preserves readsBody
      obtain ⟨u,remaining,step⟩ := frames.contract (.delta decl de)
      exact ⟨u,⟨_,by simpa only [erase_weaken] using same,remaining⟩,.cons step .refl⟩
  | beta parent lam sub =>
    cases frames with
    | @push _ _ _ _ x _ _ _ stored args tail =>
      obtain ⟨A,b,rfl,_,body⟩ := lam_parts h lam
      obtain ⟨rfl,rfl⟩ := TermRow.apply.inj (Option.some.inj (stored.symm.trans parent))
      have arg := sub _ _ body args
      rw [← erase_plug x b] at arg
      obtain ⟨u,nextFrames,step⟩ := tail.contract .beta
      exact ⟨u,⟨_,arg,nextFrames⟩,.cons step .refl⟩
  | reuse parent neutral =>
    cases frames with
    | @push _ _ _ _ x _ _ _ stored args tail =>
      obtain ⟨rfl,rfl⟩ := TermRow.apply.inj (Option.some.inj (stored.symm.trans parent))
      exact ⟨_,⟨.app focus x,Reads.app parent h args,tail⟩,.refl⟩
  | rebuild parent changed neutral out =>
    cases frames with
    | @push _ _ _ _ x _ _ _ stored args tail =>
      obtain ⟨rfl,rfl⟩ := TermRow.apply.inj (Option.some.inj (stored.symm.trans parent))
      exact ⟨_,⟨.app focus x,Reads.app out h args,tail⟩,.refl⟩

private theorem trans_steps (a : Steps s x y) (b : Steps s y z) : Steps s x z := by
  induction a with
  | refl => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem returns_steps (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (run : Returned read actual term head) {t : Tm n} (src : Reads read term (erase t)) :
    ∃ u, Reads read head (erase u) ∧ Steps (signature (v.graph ds)) t u := by
  have chain {p q} (trace : Trace read actual p q) {a : Tm n} (start : Represents read p a) :
      ∃ b, Represents read q b ∧ Steps (signature (v.graph ds)) a b := by
    induction trace generalizing a with
    | done => exact ⟨_,start,.refl⟩
    | cons m _ ih =>
      obtain ⟨u,mid,first⟩ := move_steps live packed m start
      obtain ⟨b,final,rest⟩ := ih mid
      exact ⟨b,final,trans_steps first rest⟩
  obtain ⟨u,⟨f,root,frames⟩,steps⟩ := chain run ⟨_,src,.empty⟩
  cases frames
  exact ⟨_,root,steps⟩

theorem sort_checked (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (typed : PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ term inferred)
    (normalized : Returned read actual inferred head) (sort : read head = some (.sort level)) :
    CheckedAt read (signature (v.graph ds)) term (.univ level) := by
  obtain ⟨t,T,subject,native,synth⟩ := typed
  obtain ⟨u,headRead,steps⟩ := returns_steps live packed normalized native
  have same : u = .univ level := keep_tree headRead (.univ sort)
  exact ⟨inferred,T,⟨t,T,subject,native,synth⟩,native,_,steps,same ▸ Steps.refl⟩

theorem exposure (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (normalized : Returned read actual ids[k.val] ids[h.val]) {t : Tm n} (src : Reads read ids[k.val] (erase t)) :
    Exposure (v.graph ds) (signature (v.graph ds)) n k h := by
  obtain ⟨u,rs,steps⟩ := returns_steps live packed normalized src
  exact .reduces ((physical_readback live ds k t).mp src) ((physical_readback live ds h _).mp rs) steps

theorem agreement (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (left : Returned read actual ids[k.val] head) (right : Returned read actual ids[j.val] head)
    {a b : Tm n} (ra : Reads read ids[k.val] (erase a)) (rb : Reads read ids[j.val] (erase b)) :
    Agreement (v.graph ds) (signature (v.graph ds)) n k j := by
  obtain ⟨x,rx,sx⟩ := returns_steps live packed left ra
  obtain ⟨y,ry,sy⟩ := returns_steps live packed right rb
  cases keep_tree rx ry
  exact .reduces ((physical_readback live ds k a).mp ra) ((physical_readback live ds j b).mp rb) ⟨_,sx,sy⟩

#print axioms LevelCopy.preserves
#print axioms returns_steps
#print axioms sort_checked
#print axioms exposure
#print axioms agreement
end Omega.Strengthening.Runtime.HeadReduction
