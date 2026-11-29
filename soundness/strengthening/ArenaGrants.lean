import Strengthening

namespace Omega.Strengthening.ArenaGrants
open Omega.Closure

-- A handle identifies a row, including its generation. Several handles may denote
-- the same term, and one handle can be read under more than one binder.
inductive TermRow (H : Type) where
  | variable (index : Nat)
  | sort (level : Nat)
  | constant (declaration : Nat)
  | pi (domain codomain : H)
  | lambda (domain body : H)
  | apply (function argument : H)

structure DeclRow (H : Type) where
  type : H
  body : Option H

inductive Stored (get : H → TermRow H) : {n : Nat} → H → Tm n → Prop where
  | var (i : Fin n) : get h = .variable i.val → Stored get h (.var i)
  | sort : get h = .sort l → Stored get h (.univ l)
  | const : get h = .constant i → Stored get h (.const i)
  | pi : get h = .pi a b → Stored get a A → Stored get b B → Stored get h (.pi A B)
  | lam : get h = .lambda a b → Stored get a A → Stored get b t → Stored get h (.lam A t)
  | app : get h = .apply f a → Stored get f fn → Stored get a arg → Stored get h (.app fn arg)

def RowsAgree (get : H → TermRow H) (rows : Nat → Option (DeclRow H)) (s : Sig) : Prop :=
  ∀ i, match rows i, s i with
  | none,none => True
  | some actual, some wanted =>
    Stored get actual.type wanted.ty ∧
    match actual.body, wanted.body with
    | none,none => True
    | some h,some t => Stored get h t
    | _,_ => False
  | _,_ => False

inductive Vertex (H : Type) where
  | term (h : H)
  | declaration (i : Nat)
deriving DecidableEq

def next (get : H → TermRow H) (rows : Nat → Option (DeclRow H)) : Vertex H → List (Vertex H)
  | .term h => match get h with
    | .variable _ | .sort _ => []
    | .constant i => [.declaration i]
    | .pi a b | .lambda a b | .apply a b => [.term a,.term b]
  | .declaration i => match rows i with
    | none => []
    | some d => [.term d.type] ++ (d.body.map Vertex.term).toList

inductive Represents (get : H → TermRow H) : Vertex H → Node → Prop where
  | term : Stored get h t → Represents get (.term h) (.term t)
  | declaration (i : Nat) : Represents get (.declaration i) (.decl i)

inductive Paired (p : A → B → Prop) : List A → List B → Prop where
  | nil : Paired p [] []
  | cons : p a b → Paired p xs ys → Paired p (a :: xs) (b :: ys)

theorem Paired.append (a : Paired p xs ys) (b : Paired p us vs) : Paired p (xs ++ us) (ys ++ vs) := by
  induction a with
  | nil => exact b
  | cons head _ rest => exact .cons head rest

variable {H : Type} {get : H → TermRow H} {rows : Nat → Option (DeclRow H)}
  {s : Sig} {grants : List Nat}

theorem same_edges (agrees : RowsAgree get rows s) (v : Represents get actual logical) :
    Paired (Represents get) (next get rows actual) (outgoing s logical) := by
  cases v with
  | term stored =>
    cases stored with
    | var _ row | sort row => simpa [next,outgoing,row] using (Paired.nil (p := Represents get))
    | const row =>
      simp only [next,outgoing,row]
      exact .cons (.declaration _) .nil
    | pi row a b | lam row a b | app row a b =>
      simp only [next,outgoing,row]
      exact .cons (.term a) (.cons (.term b) .nil)
  | declaration i =>
    have same := agrees i
    cases a : rows i <;> cases b : s i <;> simp [a,b] at same
    case none.none => simpa [next,outgoing,a,b] using (Paired.nil (p := Represents get))
    case some.some physical declared =>
      obtain ⟨ty,body⟩ := same
      cases field : physical.body <;> cases value : declared.body <;> simp [field,value] at body
      case none.none => simpa [next,outgoing,a,b,field,value] using Paired.cons (.term ty) .nil
      case some.some => simpa [next,outgoing,a,b,field,value] using Paired.cons (.term ty) (.cons (.term body) .nil)

private theorem left_mem (pairs : Paired p xs ys) (h : x ∈ xs) : ∃ y ∈ ys, p x y := by
  induction pairs with
  | nil => cases h
  | cons xy _ ih =>
    cases h with
    | head => exact ⟨_,by simp,xy⟩
    | tail _ rest => obtain ⟨y,hy,rel⟩ := ih rest; exact ⟨y,.tail _ hy,rel⟩

private theorem right_mem (pairs : Paired p xs ys) (h : y ∈ ys) : ∃ x ∈ xs, p x y := by
  induction pairs with
  | nil => cases h
  | cons xy _ ih =>
    cases h with
    | head => exact ⟨_,by simp,xy⟩
    | tail _ rest => obtain ⟨x,hx,rel⟩ := ih rest; exact ⟨x,.tail _ hx,rel⟩

private theorem from_heap (agrees : RowsAgree get rows s)
    (roots : Paired (Represents get) physical logical)
    (walk : Reach (next get rows) physical a) :
    ∃ b, Represents get a b ∧ Reach (outgoing s) logical b := by
  induction walk with
  | root h => obtain ⟨b,hb,rel⟩ := left_mem roots h; exact ⟨b,rel,.root hb⟩
  | step _ edge ih =>
    obtain ⟨v,rep,hv⟩ := ih
    obtain ⟨b,hb,rel⟩ := left_mem (same_edges agrees rep) edge
    exact ⟨b,rel,.step hv hb⟩

private theorem to_heap (agrees : RowsAgree get rows s)
    (roots : Paired (Represents get) physical logical)
    (walk : Reach (outgoing s) logical b) :
    ∃ a, Represents get a b ∧ Reach (next get rows) physical a := by
  induction walk with
  | root h => obtain ⟨a,ha,rel⟩ := right_mem roots h; exact ⟨a,rel,.root ha⟩
  | step _ edge ih =>
    obtain ⟨v,rep,hv⟩ := ih
    obtain ⟨a,ha,rel⟩ := right_mem (same_edges agrees rep) edge
    exact ⟨a,rel,.step hv ha⟩

-- The two traversals may visit different numbers of nodes. They reach precisely
-- the same declaration ordinals even if both operands reuse one arena handle.
theorem same_declarations (agrees : RowsAgree get rows s)
    (roots : Paired (Represents get) physical logical) (i : Nat) :
    Reach (next get rows) physical (.declaration i) ↔ Reach (outgoing s) logical (.decl i) := by
  constructor
  · intro h
    obtain ⟨_,rel,target⟩ := from_heap agrees roots h
    cases rel; exact target
  · intro h
    obtain ⟨_,rel,target⟩ := to_heap agrees roots h
    cases rel; exact target

def heapRoots (ctx : List H) (w T : H) : List (Vertex H) :=
  ctx.map Vertex.term ++ [.term w,.term T]

theorem same_roots (bindings : Paired (Represents get) (ctx.map Vertex.term) (ctxNodes Γ))
    (hw : Stored get w t) (hT : Stored get T A) :
    Paired (Represents get) (heapRoots ctx w T) (ctxNodes Γ ++ [.term t,.term A]) :=
  bindings.append (.cons (.term hw) (.cons (.term hT) .nil))

def opaqueRow (rows : Nat → Option (DeclRow H)) (i : Nat) : Prop :=
  ∃ r, rows i = some r ∧ r.body = none

theorem opaque_iff (agrees : RowsAgree get rows s) (i : Nat) :
    opaqueRow rows i ↔ ∃ d, s i = some d ∧ d.body = none := by
  have same := agrees i
  cases a : rows i <;> cases b : s i <;> simp [a,b] at same
  case none.none => simp [opaqueRow,a]
  case some.some physical declared =>
    cases hp : physical.body <;> cases hd : declared.body <;> simp_all [opaqueRow]

-- A recorded path starts at an input, follows each successive stored edge and
-- ends at the requested vertex. This is the finite-path postcondition of Verus.
inductive Following (edges : V → List V) : V → List V → V → Prop where
  | stop (v : V) : Following edges v [] v
  | step : w ∈ edges v → Following edges w trail target → Following edges v (w :: trail) target

def ByPath (edges : V → List V) (starts : List V) (target : V) :=
  ∃ v ∈ starts, ∃ trail, Following edges v trail target

private theorem Following.append_step (walk : Following edges v trail target) (edge : w ∈ edges target) :
    Following edges v (trail ++ [w]) w := by
  induction walk with
  | stop => exact .step edge (.stop _)
  | step next _ ih => exact .step next (ih edge)

theorem path_iff_reach : ByPath edges starts target ↔ Reach edges starts target := by
  constructor
  · rintro ⟨v,root,trail,walk⟩
    have start := Reach.root (next := edges) root
    clear root
    induction walk with
    | stop => exact start
    | step edge _ ih => exact ih (.step start edge)
  · intro reach
    induction reach with
    | root h => exact ⟨_,h,[],.stop _⟩
    | step _ edge ih =>
      obtain ⟨v,root,trail,walk⟩ := ih
      exact ⟨v,root,trail ++ [_],walk.append_step edge⟩

-- This is the output contract of the source traversal. Membership is stated
-- over physical handles and their graph, independently of any typing derivation.
def Report (get : H → TermRow H) (rows : Nat → Option (DeclRow H))
    (physical : List (Vertex H)) (found : List Nat) : Prop :=
  ∀ i, i ∈ found ↔ ByPath (next get rows) physical (.declaration i) ∧ opaqueRow rows i

-- A bounded, completed reference run supplies a report directly for comparison
-- with compiled Rust on the same arena rows. Bounds affect only completion.
def walk [DecidableEq V] (edges : V → List V) : Nat → (seen pending : List V) →
    Option { out : List V // Run edges seen pending out }
  | 0,_,_ => none
  | _+1,seen,[] => some ⟨seen,.stop seen⟩
  | steps+1,seen,x :: pending =>
    if old : x ∈ seen then
      (walk edges steps seen pending).map fun done => ⟨done.val,.skip old done.property⟩
    else (walk edges steps (x :: seen) (edges x ++ pending)).map fun done => ⟨done.val,.visit done.property⟩

def onlyOpaque (rows : Nat → Option (DeclRow H)) : Vertex H → Option Nat
  | .term _ => none
  | .declaration i => match rows i with
    | none => none
    | some row => if row.body.isNone then some i else none

private theorem emits (rows : Nat → Option (DeclRow H)) (v : Vertex H) (i : Nat) :
    onlyOpaque rows v = some i ↔ v = .declaration i ∧ opaqueRow rows i := by
  cases v with
  | term => simp [onlyOpaque]
  | declaration j =>
    cases h : rows j with
    | none =>
      simp only [onlyOpaque,h,reduceCtorEq,false_iff,Vertex.declaration.injEq]
      rintro ⟨rfl,d,hit,_⟩; rw [h] at hit; contradiction
    | some r =>
      cases hb : r.body with
      | none =>
        simp only [onlyOpaque,h,hb,Option.isNone_none,ite_true,Option.some.injEq,Vertex.declaration.injEq]
        exact ⟨fun eq => ⟨eq,eq ▸ ⟨r,h,hb⟩⟩,And.left⟩
      | some b =>
        simp only [onlyOpaque,h,hb,Option.isNone_some,ite_false,reduceCtorEq,false_iff,Vertex.declaration.injEq]
        rintro ⟨rfl,d,hit,absent⟩; rw [h] at hit; cases hit; rw [hb] at absent; contradiction

theorem completed_report [DecidableEq H] (done : Run (next get rows) [] physical out) :
    Report get rows physical (out.filterMap (onlyOpaque rows)) := by
  intro i
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,output⟩
    obtain ⟨rfl,op⟩ := (emits rows v i).mp output
    exact ⟨path_iff_reach.mpr ((reach_iff_visited done _).mpr hv),op⟩
  · rintro ⟨reach,op⟩
    exact ⟨.declaration i,(reach_iff_visited done _).mp (path_iff_reach.mp reach),
      (emits rows _ i).mpr ⟨rfl,op⟩⟩

theorem report_exact (agrees : RowsAgree get rows s)
    (roots : Paired (Represents get) physical logical)
    (report : Report get rows physical found) (i : Nat) :
    i ∈ found ↔ Seen s logical (.decl i) ∧ ∃ d, s i = some d ∧ d.body = none :=
  (report i).trans (and_congr (path_iff_reach.trans (same_declarations agrees roots i)) (opaque_iff agrees i))

theorem grants_preserve_judgment {Γ : Ctx n} {t A : Tm n}
    (wf : GoodSig s) (ctx : GoodCtx s Γ) (typed : Checks s Γ t A)
    (agrees : RowsAgree get rows s)
    (physicalBindings : Paired (Represents get) (handles.map Vertex.term) (ctxNodes Γ))
    (hw : Stored get w t) (hT : Stored get T A)
    (report : Report get rows (heapRoots handles w T) found)
    (policy : found.all (fun i => grants.contains i) = true) :
    ∃ q, GoodSig q ∧ GoodCtx q Γ ∧ Checks q Γ t A ∧
      (∀ i d, q i = some d → d.body = none → i ∈ grants) := by
  apply graph_authorization wf ctx typed
  intro i d seen row op
  have used := (report_exact agrees (same_roots physicalBindings hw hT) report i).mpr ⟨seen,d,row,op⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp policy i used)

#print axioms same_declarations
#print axioms report_exact
#print axioms completed_report
#print axioms grants_preserve_judgment
end Omega.Strengthening.ArenaGrants
