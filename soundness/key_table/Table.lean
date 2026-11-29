import Std

namespace Omega.KeyTable

/-- Handles and row numbers inhabit separate type parameters. -/
structure Node (P H : Type) where
  payload : P
  children : List H

inductive Tree (P : Type) where
  | node (payload : P) (children : List (Tree P))

/-- The location-free row decoder recovers the payload and the ordered indices. -/
structure RowCodec (P B : Type) where
  encode : Node P Nat → B
  decode : B → Option (Node P Nat)
  legal : P → Nat → Prop
  roundtrip : ∀ row, legal row.payload row.children.length →
    (∀ i ∈ row.children, i < 2^32) → decode (encode row) = some row

variable {P H B : Type}

def expand (codec : RowCodec P B) (b : B) (prior : List (Tree P)) : Option (Tree P) := do
  let row ← codec.decode b
  let kids ← row.children.mapM (fun i => prior[i]?)
  return .node row.payload kids

private theorem mapSome {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.mapM_cons, h a (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem mapPreserved {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x y, f x = some y → g x = some y) {ys : List β}
    (done : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => simpa using done
  | cons a as ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at done
    | some b =>
      cases hb : as.mapM f with
      | none => simp [List.mapM_cons, ha, hb] at done
      | some bs =>
        have ga := h a b ha
        have gb := ih hb
        simpa [List.mapM_cons,ga,gb,ha,hb] using done

private theorem prefix_get {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) (ys : List α) : (xs ++ ys)[i]? = some a := by
  have bound : i < xs.length := by
    cases e : decide (i < xs.length) with
    | true => exact of_decide_eq_true e
    | false =>
      have hn : xs.length ≤ i := Nat.le_of_not_gt (of_decide_eq_false e)
      simp [List.getElem?_eq_none hn] at h
  simpa [List.getElem?_append_left bound] using h

theorem expand_append (codec : RowCodec P B) {row : B} {xs : List (Tree P)} {tree : Tree P}
    (decoded : expand codec row xs = some tree) (extra : List (Tree P)) :
    expand codec row (xs ++ extra) = some tree := by
  unfold expand at *
  cases h : codec.decode row with
  | none => simp [h] at decoded
  | some n =>
    cases k : n.children.mapM (fun i => xs[i]?) with
    | none => simp [h,k] at decoded
    | some ts =>
      have ext := mapPreserved n.children _ (fun i => (xs ++ extra)[i]?)
        (fun _ _ hi => prefix_get hi extra) k
      simpa [h,k,ext] using decoded

/-- Every row decodes using only its predecessors, including rows shared by many roots. -/
inductive Ordered (codec : RowCodec P B) : List (B × Tree P) → Prop where
  | empty : Ordered codec []
  | append {prior code t} : Ordered codec prior →
      expand codec code (prior.map Prod.snd) = some t →
      Ordered codec (prior ++ [(code,t)])

theorem lookup_decodes (codec : RowCodec P B) {rows : List (B × Tree P)} (h : Ordered codec rows)
    {i : Nat} {code : B} {t : Tree P} (found : rows[i]? = some (code,t)) :
    expand codec code (rows.map Prod.snd) = some t := by
  induction h with
  | empty => simp at found
  | @append prev b v h hb ih =>
    simp only [List.map_append,List.map_cons,List.map_nil]
    by_cases before : i < prev.length
    · exact expand_append codec (ih (by simpa [List.getElem?_append_left before] using found)) [v]
    · have he := List.getElem?_append_right (l₂ := [(b,v)]) (Nat.le_of_not_gt before)
      rw [he] at found
      cases index : i - prev.length with
      | zero =>
        simp [index] at found
        obtain ⟨rfl,rfl⟩ := found
        exact expand_append codec hb [v]
      | succ j => simp [index] at found

structure Writer (H B P : Type) where
  rows : List (B × Tree P)
  byHandle : H → Option Nat
  byBytes : B → Option Nat
  owners : List H

def update [DecidableEq α] (m : α → Option Nat) (x : α) (i : Nat) :=
  fun y => if y = x then some i else m y

structure Valid (codec : RowCodec P B) (source : H → Tree P) (s : Writer H B P) : Prop where
  ordered : Ordered codec s.rows
  handle : ∀ h i, s.byHandle h = some i → (s.rows.map Prod.snd)[i]? = some (source h)
  bytes : ∀ b i, s.byBytes b = some i → ∃ t, s.rows[i]? = some (b,t)
  owners_length : s.owners.length = s.rows.length
  unique_owners : s.owners.Nodup
  owners_assigned : ∀ k ∈ s.owners, (s.byHandle k).isSome

/-- Enumerate a live subgraph of one arena. Slots are one-based unsigned 32-bit numbers. -/
structure LiveSlots (H : Type) where
  handles : List H
  covers : ∀ h, h ∈ handles
  representable : handles.length < 2^32

theorem room_for_new_row {codec : RowCodec P B} {src : H → Tree P} {s : Writer H B P}
    (v : Valid codec src s) (slots : LiveSlots H) {h : H} (absent : s.byHandle h = none) :
    s.rows.length + 1 < 2^32 := by
  have fresh : h ∉ s.owners := fun mem => by simpa [absent] using v.owners_assigned h mem
  have nd : (h :: s.owners).Nodup := List.nodup_cons.mpr ⟨fresh,v.unique_owners⟩
  have bound := nd.length_le_of_subset (l₂ := slots.handles) (fun _ _ => slots.covers _)
  simp only [List.length_cons,v.owners_length] at bound
  exact Nat.lt_of_le_of_lt bound slots.representable


variable [DecidableEq H] [DecidableEq B]

/-- Intern the exact row bytes. Reusing an index keeps the original byte table. -/
def intern (s : Writer H B P) (h : H) (b : B) (tree : Tree P) : Writer H B P × Nat :=
  match s.byBytes b with
  | some i => ({s with byHandle := update s.byHandle h i}, i)
  | none =>
    let i := s.rows.length
    (⟨s.rows ++ [(b,tree)], update s.byHandle h i, update s.byBytes b i, h :: s.owners⟩, i)

theorem intern_correct {codec : RowCodec P B} {src : H → Tree P} {s : Writer H B P}
    (valid : Valid codec src s) (h : H) (b : B) (absent : s.byHandle h = none)
    (decoded : expand codec b (s.rows.map Prod.snd) = some (src h)) :
    let result := intern s h b (src h)
    Valid codec src result.1 ∧ result.1.byHandle h = some result.2 ∧
      (∀ k, (s.byHandle k).isSome → (result.1.byHandle k).isSome) := by
  cases hb : s.byBytes b with
  | some i =>
    obtain ⟨t,ht⟩ := valid.bytes b i hb
    have den := lookup_decodes codec valid.ordered ht
    rw [decoded] at den
    have atIndex : (s.rows.map Prod.snd)[i]? = some (src h) := by
      simp [List.getElem?_map, ht, Option.some.inj den]
    simp only [intern,hb]
    refine ⟨⟨valid.ordered,?_,valid.bytes,valid.owners_length,valid.unique_owners,?_⟩, by simp [update],?_⟩
    · intro k j hk
      by_cases e : k = h
      · subst k
        simp [update] at hk
        simpa [← hk] using atIndex
      · exact valid.handle k j (by simpa [update,e] using hk)
    · intro k mem
      by_cases e : k = h
      · simp [update,e]
      · simpa [update,e] using valid.owners_assigned k mem
    · intro k old
      by_cases e : k = h <;> simp_all [update]
  | none =>
    simp only [intern,hb]
    refine ⟨⟨.append valid.ordered decoded,?_,?_,by simp [valid.owners_length],?_,?_⟩, by simp [update],?_⟩
    · intro k j hk
      simp only [List.map_append,List.map_cons,List.map_nil]
      by_cases e : k = h
      · subst k
        simp [update] at hk
        subst j
        simp
      · exact prefix_get (valid.handle k j (by simpa [update,e] using hk)) _
    · intro code j hj
      by_cases e : code = b
      · subst code
        simp [update] at hj
        subst j
        exact ⟨src h,by simp⟩
      · obtain ⟨t,ht⟩ := valid.bytes code j (by simpa [update,e] using hj)
        exact ⟨t, prefix_get ht _⟩
    · exact List.nodup_cons.mpr ⟨fun mem => by simpa [absent] using valid.owners_assigned h mem,valid.unique_owners⟩
    · intro k mem
      by_cases e : k = h
      · simp [update,e]
      · exact (by simpa [update,e] using valid.owners_assigned k ((List.mem_cons.mp mem).resolve_left e))
    · intro k old
      by_cases e : k = h <;> simp_all [update]

/-- Encoding an available row replaces each live child with its already assigned row index. -/
def emit (codec : RowCodec P B) (get : H → Node P H) (source : H → Tree P)
    (s : Writer H B P) (h : H) : Option (Writer H B P × Nat) := do
  let row := get h
  let indices ← row.children.mapM s.byHandle
  let bytes := codec.encode ⟨row.payload,indices⟩
  return intern s h bytes (source h)

theorem emit_correct {codec : RowCodec P B} {source : H → Tree P} {get : H → Node P H}
    {s : Writer H B P} (v : Valid codec source s) (h : H)
    (slots : LiveSlots H) (legal : codec.legal (get h).payload (get h).children.length) (absent : s.byHandle h = none)
    (unfolds : source h = .node (get h).payload ((get h).children.map source))
    (ready : ∀ k ∈ (get h).children, (s.byHandle k).isSome) :
    ∃ s' i, emit codec get source s h = some (s',i) ∧ Valid codec source s' ∧
      s'.byHandle h = some i ∧ (∀ k, (s.byHandle k).isSome → (s'.byHandle k).isSome) := by
  let index := fun k => (s.byHandle k).getD 0
  have idx : ∀ k ∈ (get h).children, s.byHandle k = some (index k) := by
    intro k hk
    have present := ready k hk
    cases eq : s.byHandle k <;> simp_all [index]
  let bytes := codec.encode ⟨(get h).payload, (get h).children.map index⟩
  have room := room_for_new_row v slots absent
  have bounded : ∀ j ∈ (get h).children.map index, j < 2^32 := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp (v.handle k _ (idx k hk))
    simp only [List.length_map] at bound
    omega
  have lifted : ((get h).children.map index).mapM (fun j => (s.rows.map Prod.snd)[j]?) =
      some ((get h).children.map source) := by
    rw [List.mapM_map]
    exact mapSome _ _ _ (fun k hk => v.handle k _ (idx k hk))
  have dec : expand codec bytes (s.rows.map Prod.snd) = some (source h) := by
    unfold expand
    rw [show codec.decode bytes = _ from codec.roundtrip _ (by simpa using legal) bounded]
    change ((List.mapM (fun j => (s.rows.map Prod.snd)[j]?) ((get h).children.map index)).bind
      (fun kids => some (.node (get h).payload kids))) = some (source h)
    rw [lifted,unfolds]
    rfl
  let r := intern s h bytes (source h)
  exact ⟨r.1,r.2,by simp [emit, mapSome _ _ _ idx, r,bytes], intern_correct v h bytes absent dec⟩


inductive Step (H : Type) where
  | visit (h : H)
  | emit (h : H)

abbrev State (H B P : Type) := Writer H B P × List (Step H)

/-- The stack is written top-first. Rust appends reversed children to its top-last vector. -/
def advance (codec : RowCodec P B) (get : H → Node P H) (src : H → Tree P) :
    State H B P → Option (State H B P)
  | (_,[]) => none
  | (s,.visit h :: todo) =>
    if (s.byHandle h).isSome then some (s,todo)
    else some (s,(get h).children.map Step.visit ++ .emit h :: todo)
  | (s,.emit h :: todo) =>
    if (s.byHandle h).isSome then some (s,todo)
    else (emit codec get src s h).map (fun r => (r.1,todo))

inductive Runs {α : Type} (step : α → Option α) : α → α → Prop where
  | refl (s) : Runs step s s
  | next {s t u} : step s = some t → Runs step t u → Runs step s u

theorem Runs.trans {α : Type} {step : α → Option α} {a b c : α}
    (ab : Runs step a b) (bc : Runs step b c) : Runs step a c := by
  induction ab with
  | refl => exact bc
  | next h _ ih => exact .next h (ih bc)

abbrev Knows (s : Writer H B P) (h : H) := (s.byHandle h).isSome = true

structure Completed (codec : RowCodec P B) (get : H → Node P H) (src : H → Tree P)
    (s s' : Writer H B P) (work rest : List (Step H)) (roots : List H) : Prop where
  run : Runs (advance codec get src) (s,work) (s',rest)
  valid : Valid codec src s'
  keeps : ∀ k, Knows s k → Knows s' k
  known : ∀ k ∈ roots, Knows s' k

private theorem visits {codec : RowCodec P B} {get : H → Node P H} {src : H → Tree P}
    (hs : List H)
    (one : ∀ k ∈ hs, ∀ s rest, Valid codec src s →
      ∃ s', Completed codec get src s s' (.visit k :: rest) rest [k])
    (s : Writer H B P) (rest : List (Step H)) (v : Valid codec src s) :
    ∃ s', Completed codec get src s s' (hs.map Step.visit ++ rest) rest hs := by
  induction hs generalizing s with
  | nil => exact ⟨s,.refl _,v,fun _ => id,by simp⟩
  | cons k ks ih =>
    obtain ⟨s₁,first⟩ := one k (by simp) s (ks.map Step.visit ++ rest) v
    obtain ⟨s₂,others⟩ := ih (fun h hh => one h (by simp [hh])) s₁ first.valid
    refine ⟨s₂,first.run.trans others.run,others.valid,fun h hn => others.keeps h (first.keeps h hn),?_⟩
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hin
    · exact others.keeps _ (first.known _ (by simp))
    · exact others.known h hin

/-- Any live root whose child relation is well-founded finishes on the actual LIFO schedule. -/
theorem visit_completes (codec : RowCodec P B) (get : H → Node P H) (src : H → Tree P)
    (unfolds : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (slots : LiveSlots H) (legal : ∀ h, codec.legal (get h).payload (get h).children.length)
    (h : H) (liveDag : Acc (fun k h => k ∈ (get h).children) h)
    (s : Writer H B P) (rest : List (Step H)) (v : Valid codec src s) :
    ∃ s', Completed codec get src s s' (.visit h :: rest) rest [h] := by
  induction liveDag generalizing s rest with
  | intro h _ ih =>
    by_cases known : Knows s h
    · refine ⟨s,.next (by simp only [advance,ite_eq_left known]) (.refl _),v,fun _ => id,?_⟩
      simpa using known
    · obtain ⟨mid,children⟩ := visits (get h).children (fun k hk => ih k hk) s (.emit h :: rest) v
      have visitStep : advance codec get src (s,.visit h :: rest) =
          some (s,(get h).children.map Step.visit ++ .emit h :: rest) := by simp only [advance,ite_eq_right known]
      by_cases stored : Knows mid h
      · refine ⟨mid,.next visitStep (children.run.trans (.next (by simp only [advance,ite_eq_left stored]) (.refl _))),
          children.valid,children.keeps,?_⟩
        simpa using stored
      · obtain ⟨s',i,eh,v',assigned,keeps⟩ := emit_correct children.valid h slots (legal h) (by simpa [Knows] using stored) (unfolds h) children.known
        have e : advance codec get src (mid,.emit h :: rest) = some (s',rest) := by
          simp only [advance,ite_eq_right stored,eh,Option.map_some]
        refine ⟨s',.next visitStep (children.run.trans (.next e (.refl _))),v',
          fun k kh => keeps k (children.keeps k kh),?_⟩
        simp [Knows,assigned]


/-- Previously live receiver handles retain their structural trees across insertion. -/
structure Arena (P A K : Type) where
  meaning : A → K → Option (Tree P)
  insert : A → Node P K → Option (A × K)
  room : A → Nat
  available : ∀ a n, 0 < room a → ∃ a' h, insert a n = some (a',h)
  remaining : ∀ a n a' h, insert a n = some (a',h) → room a ≤ room a' + 1
  keeps : ∀ a n a' h k t, insert a n = some (a',h) → meaning a k = some t → meaning a' k = some t
  stores : ∀ a n a' h kids, insert a n = some (a',h) → n.children.mapM (meaning a) = some kids →
    meaning a' h = some (.node n.payload kids)

abbrev Bytes := List UInt8

/-- A row reads its own bytes from the front of an arbitrary remaining input. -/
structure Prefix (codec : RowCodec P Bytes) where
  readRow : Bytes → Option (Node P Nat × Bytes)
  reads : ∀ b n tail, codec.decode b = some n → readRow (b ++ tail) = some (n,tail)

/-- Exactly the successful row contract used by the Verus row proofs. It constrains
    the reader only on produced, representable rows, with arbitrary following bytes. -/
structure CheckedRows (P : Type) where
  encode : Node P Nat → Bytes
  read : Bytes → Option (Node P Nat × Bytes)
  legal : P → Nat → Prop
  exactPrefix : ∀ row, legal row.payload row.children.length → (∀ i ∈ row.children, i < 2^32) →
    ∀ tail, read (encode row ++ tail) = some (row,tail)

def Produced (c : CheckedRows P) (b : Bytes) (r : Node P Nat) :=
  c.legal r.payload r.children.length ∧ (∀ i ∈ r.children, i < 2^32) ∧ c.encode r = b

private theorem unique_row (c : CheckedRows P) {b : Bytes} {r q : Node P Nat}
    (hr : Produced c b r) (hq : Produced c b q) : r = q := by
  have x := c.exactPrefix r hr.1 hr.2.1 []
  have y := c.exactPrefix q hq.1 hq.2.1 []
  rw [hr.2.2] at x
  rw [hq.2.2,x] at y
  exact (Prod.mk.inj (Option.some.inj y)).1

noncomputable def normalized (c : CheckedRows P) (b : Bytes) : Option (Node P Nat) := by
  classical
  exact if h : ∃ r, Produced c b r then some h.choose else none

noncomputable def CheckedRows.codec (c : CheckedRows P) : RowCodec P Bytes where
  encode := c.encode
  decode := normalized c
  legal := c.legal
  roundtrip := by
    intro r legal bounded
    have good : Produced c (c.encode r) r := ⟨legal,bounded,rfl⟩
    have existsRow := Exists.intro r good
    simp only [normalized, dite_eq_left existsRow]
    exact congrArg some (unique_row c existsRow.choose_spec good)

noncomputable def CheckedRows.prefixReader (c : CheckedRows P) : Prefix c.codec where
  readRow := c.read
  reads := by
    classical
    intro b n tail eq
    change normalized c b = some n at eq
    unfold normalized at eq
    split at eq
    next yes =>
      have good := yes.choose_spec
      obtain rfl := Option.some.inj eq
      simpa only [good.2.2] using c.exactPrefix _ good.1 good.2.1 tail
    next => simp at eq

variable {A K : Type}

inductive Paired {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Paired r [] []
  | cons {h t hs ts} : r h t → Paired r hs ts → Paired r (h::hs) (t::ts)

private theorem Paired.snoc {α β : Type} {r : α → β → Prop} {hs : List α} {ts : List β}
    (p : Paired r hs ts) {h t} (v : r h t) : Paired r (hs++[h]) (ts++[t]) := by
  induction p with
  | nil => exact .cons v .nil
  | cons a _ ih => exact .cons a ih

private theorem Paired.imp {α β : Type} {r q : α → β → Prop} {hs : List α} {ts : List β}
    (p : Paired r hs ts) (f : ∀ h t, r h t → q h t) : Paired q hs ts := by
  induction p with
  | nil => exact .nil
  | cons a _ ih => exact .cons (f _ _ a) ih

abbrev Rel (api : Arena P A K) (a : A) (handles : List K) (xs : List (Tree P)) :=
  Paired (fun k t => api.meaning a k = some t) handles xs

private theorem paired_at {α β : Type} {r : α → β → Prop} {hs : List α} {ts : List β}
    (rel : Paired r hs ts) {i : Nat} {t : β} (hit : ts[i]? = some t) :
    ∃ k, hs[i]? = some k ∧ r k t := by
  induction rel generalizing i t with
  | nil => simp at hit
  | cons hr _ ih =>
    cases i with
    | zero => simp at hit; subst t; exact ⟨_,rfl,hr⟩
    | succ i => exact ih hit

private theorem relocated (api : Arena P A K) (a : A) {hs : List K} {ts : List (Tree P)}
    (rel : Rel api a hs ts) (ids : List Nat) {kids : List (Tree P)}
    (d : ids.mapM (fun j => ts[j]?) = some kids) :
    ∃ handles, ids.mapM (fun j => hs[j]?) = some handles ∧ handles.mapM (api.meaning a) = some kids := by
  induction ids generalizing kids with
  | nil => simp at d; subst kids; exact ⟨[],rfl,rfl⟩
  | cons i ids ih =>
    cases hi : ts[i]? with
    | none => simp [List.mapM_cons,hi] at d
    | some t =>
      cases hr : ids.mapM (fun j => ts[j]?) with
      | none => simp [List.mapM_cons,hi,hr] at d
      | some rest =>
        simp [List.mapM_cons,hi,hr] at d
        subst kids
        obtain ⟨h,hh,ht⟩ := paired_at rel hi
        obtain ⟨ks,hks,hrest⟩ := ih hr
        exact ⟨h::ks,by simp [List.mapM_cons,hh,hks],by simp [List.mapM_cons,ht,hrest]⟩

structure ReaderState (A K : Type) where
  arena : A
  handles : List K
  unread : Bytes

def readOne {codec : RowCodec P Bytes} (prefixReader : Prefix codec) (api : Arena P A K)
    (s : ReaderState A K) : Option (ReaderState A K) := do
  let (row, tail) ← prefixReader.readRow s.unread
  let kids ← row.children.mapM (fun i => s.handles[i]?)
  let (arena,handle) ← api.insert s.arena ⟨row.payload,kids⟩
  return ⟨arena,s.handles ++ [handle],tail⟩

def readTable {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K) :
    Nat → ReaderState A K → Option (ReaderState A K)
  | 0, s => some s
  | n+1, s => (readOne pr api s).bind (readTable pr api n)

abbrev Preserves (api : Arena P A K) (a b : A) :=
  ∀ k t, api.meaning a k = some t → api.meaning b k = some t

private theorem one_row {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    (a : A) (hs : List K) (ts : List (Tree P)) (rel : Rel api a hs ts)
    (b tail : Bytes) (t : Tree P) (ok : expand codec b ts = some t) (space : 0 < api.room a) :
    ∃ a' k, readOne pr api ⟨a,hs,b++tail⟩ = some ⟨a',hs++[k],tail⟩ ∧
      Rel api a' (hs++[k]) (ts++[t]) ∧ Preserves api a a' ∧ api.room a ≤ api.room a'+1 := by
  cases hd : codec.decode b with
  | none => simp [expand,hd] at ok
  | some row =>
    cases hk : row.children.mapM (fun j => ts[j]?) with
    | none => simp [expand,hd,hk] at ok
    | some kids =>
      simp [expand,hd,hk] at ok
      subst t
      obtain ⟨children,indices,trees⟩ := relocated api a rel row.children hk
      obtain ⟨a',h,inserted⟩ := api.available a ⟨row.payload,children⟩ space
      have keep : Preserves api a a' := fun k t old => api.keeps _ _ _ _ k t inserted old
      refine ⟨a',h,by simp [readOne, pr.reads b row tail hd, indices,inserted],?_,keep,api.remaining _ _ _ _ inserted⟩
      exact (rel.imp keep).snoc (api.stores _ _ _ _ _ inserted trees)

theorem readTable_snoc {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    (n : Nat) (s : ReaderState A K) :
    readTable pr api (n+1) s = (readTable pr api n s).bind (readOne pr api) := by
  induction n generalizing s with
  | zero => simp [readTable]
  | succ n ih =>
    change ((readOne pr api s).bind (readTable pr api (n+1))) = (((readOne pr api s).bind (readTable pr api n)).bind (readOne pr api))
    cases h : readOne pr api s with
    | none => rfl
    | some t => exact ih t

/-- Reading the concatenated row bytes preserves arbitrary live data in a pre-existing arena.
    Only the per-certificate vector of row handles starts empty. -/
theorem table_decodes {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    {rows : List (Bytes × Tree P)} (h : Ordered codec rows) (a : A) (tail : Bytes)
    (space : rows.length ≤ api.room a) :
    ∃ a' hs, readTable pr api rows.length ⟨a,[],rows.flatMap Prod.fst ++ tail⟩ = some ⟨a',hs,tail⟩ ∧
      Rel api a' hs (rows.map Prod.snd) ∧ Preserves api a a' ∧
      api.room a ≤ api.room a' + rows.length := by
  induction h generalizing tail with
  | empty => exact ⟨a,[],rfl,.nil,fun _ _ => id,by simp⟩
  | @append prev b t _ hb ih =>
    simp at space
    obtain ⟨mid,handles,run,rel,keep,room⟩ := ih (b++tail) (by omega)
    have additional : 0 < api.room mid := by omega
    obtain ⟨a',k,last,rel',keep',room'⟩ := one_row pr api mid handles _ rel b tail t hb additional
    refine ⟨a',handles++[k],?_,by simpa using rel',fun k t ht => keep' _ _ (keep k t ht),by simp; omega⟩
    simpa [List.flatMap_append, List.append_assoc, readTable_snoc,run] using last


def emptyWriter : Writer H B P := ⟨[], fun _ => none, fun _ => none, []⟩

omit [DecidableEq H] [DecidableEq B] in
private theorem empty_valid (codec : RowCodec P B) (src : H → Tree P) :
    Valid codec src emptyWriter := by
  exact ⟨.empty,by simp [emptyWriter],by simp [emptyWriter],rfl,.nil,by simp [emptyWriter]⟩

private theorem roots_roundtrip_aux (codec : RowCodec P Bytes) (pr : Prefix codec) (api : Arena P A K)
    (get : H → Node P H) (src : H → Tree P) (slots : LiveSlots H)
    (structural : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (legal : ∀ h, codec.legal (get h).payload (get h).children.length)
    (roots : List H) (dag : ∀ h ∈ roots, Acc (fun k p => k ∈ (get p).children) h) :
    ∃ s, Runs (advance codec get src) (emptyWriter,roots.map Step.visit) (s,[]) ∧
      ∀ (a : A) (suffix : Bytes), s.rows.length ≤ api.room a →
      ∃ a' handles, readTable pr api s.rows.length ⟨a,[],s.rows.flatMap Prod.fst ++ suffix⟩ =
          some ⟨a',handles,suffix⟩ ∧ Preserves api a a' ∧
        ∀ h ∈ roots, ∃ i k, s.byHandle h = some i ∧ handles[i]? = some k ∧ api.meaning a' k = some (src h) := by
  obtain ⟨s,finished⟩ := visits roots (fun k hk => visit_completes codec get src structural slots legal k (dag k hk))
    emptyWriter [] (empty_valid codec src)
  refine ⟨s,by simpa using finished.run,?_⟩
  intro a suffix room
  obtain ⟨a',hs,read,rel,keep,_⟩ := table_decodes pr api finished.valid.ordered a suffix room
  refine ⟨a',hs,read,keep,?_⟩
  intro h hh
  have know := finished.known h hh
  cases he : s.byHandle h with
  | none => simp [Knows,he] at know
  | some i =>
    obtain ⟨k,hk,m⟩ := paired_at rel (finished.valid.handle h i he)
    exact ⟨i,k,rfl,hk,m⟩

/-- Compose the checked row-prefix, arena and table contracts for all selected roots. -/
theorem roots_roundtrip (rows : CheckedRows P) (api : Arena P A K)
    (get : H → Node P H) (src : H → Tree P) (slots : LiveSlots H)
    (structural : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (legal : ∀ h, rows.legal (get h).payload (get h).children.length)
    (roots : List H) (dag : ∀ h ∈ roots, Acc (fun k p => k ∈ (get p).children) h) :
    ∃ s, Runs (advance rows.codec get src) (emptyWriter,roots.map Step.visit) (s,[]) ∧
      ∀ (a : A) (suffix : Bytes), s.rows.length ≤ api.room a →
      ∃ a' handles, readTable rows.prefixReader api s.rows.length ⟨a,[],s.rows.flatMap Prod.fst ++ suffix⟩ =
          some ⟨a',handles,suffix⟩ ∧ Preserves api a a' ∧
        ∀ h ∈ roots, ∃ i k, s.byHandle h = some i ∧ handles[i]? = some k ∧ api.meaning a' k = some (src h) :=
  roots_roundtrip_aux rows.codec rows.prefixReader api get src slots structural legal roots dag

/-- Expose the writer invariant to clients that frame a whole certificate after the table. -/
theorem writer_valid (rows : CheckedRows P) (get : H → Node P H) (src : H → Tree P)
    (slots : LiveSlots H) (structural : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (legal : ∀ h, rows.legal (get h).payload (get h).children.length)
    (roots : List H) (dag : ∀ h ∈ roots, Acc (fun k p => k ∈ (get p).children) h) :
    ∃ s, Runs (advance rows.codec get src) (emptyWriter,roots.map Step.visit) (s,[]) ∧
      Valid rows.codec src s ∧ ∀ h ∈ roots, Knows s h := by
  obtain ⟨s,doneRun⟩ := visits roots
    (fun k hk => visit_completes rows.codec get src structural slots legal k (dag k hk))
    emptyWriter [] (empty_valid rows.codec src)
  exact ⟨s,by simpa using doneRun.run,doneRun.valid,doneRun.known⟩
#print axioms room_for_new_row
#print axioms roots_roundtrip

end Omega.KeyTable
