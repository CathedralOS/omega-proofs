import Table

namespace Omega.KeyFraming
open Omega.KeyTable

abbrev Read (α : Type) := Bytes → Option (α × Bytes)

structure Codec (α : Type) where
  put : α → Bytes → Bytes
  get : Read α
  ok : ∀ x rest, get (put x rest) = some (x, rest)

def byte : Codec UInt8 where
  put := List.cons
  get
    | b :: bs => some (b,bs)
    | [] => none
  ok := by intros; rfl

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  put x rest := a.put x.1 (b.put x.2 rest)
  get bs := do
    let (x,bs) ← a.get bs
    let (y,bs) ← b.get bs
    return ((x,y),bs)
  ok := by rintro ⟨x,y⟩ bs; simp [a.ok,b.ok]

abbrev Word := Fin (2^32)

def little (n : Word) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (n.val.toUInt8,(n.val / 256).toUInt8,(n.val / 65536).toUInt8,(n.val / 16777216).toUInt8)

def joinWord (b : UInt8 × UInt8 × UInt8 × UInt8) : Word :=
  ⟨(b.1.toNat + 256*b.2.1.toNat + 65536*b.2.2.1.toNat + 16777216*b.2.2.2.toNat) % 2^32,
    Nat.mod_lt _ (by decide)⟩

def word : Codec Word :=
  let bytes := pair byte (pair byte (pair byte byte))
  {put := fun n => bytes.put (little n)
   get := fun bs => (bytes.get bs).map (fun (v,rest) => (joinWord v,rest))
   ok := by
     intro n rest
     simp only [bytes.ok,Option.map_some]
     suffices joinWord (little n) = n by simp [this]
     apply Fin.ext
     simp [joinWord,little,UInt8.toNat_ofNat',Nat.toUInt8]
     have h := n.isLt
     omega}

inductive Kind where
  | ordinary
  | inductiveFamily (familyCount index params constructors : Word)
  | constructor (family index : Word)
  | recursor (family : Word)

def kind : Codec Kind where
  put k bs := match k with
    | .ordinary => 0 :: bs
    | .inductiveFamily m i p n => 1 :: word.put m (word.put i (word.put p (word.put n bs)))
    | .constructor f i => 2 :: word.put f (word.put i bs)
    | .recursor f => 3 :: word.put f bs
  get
    | 0 :: bs => some (.ordinary,bs)
    | 1 :: bs => ((pair word (pair word (pair word word))).get bs).map
        (fun ((m,i,p,n),rest) => (.inductiveFamily m i p n,rest))
    | 2 :: bs => ((pair word word).get bs).map (fun ((f,i),rest) => (.constructor f i,rest))
    | 3 :: bs => (word.get bs).map (fun (f,rest) => (.recursor f,rest))
    | _ => none
  ok := by intro k rest; cases k <;> simp [pair,word.ok]

def optional (a : Codec α) : Codec (Option α) where
  put x bs := match x with
    | none => 0 :: bs
    | some v => 1 :: a.put v bs
  get
    | 0 :: bs => some (none,bs)
    | 1 :: bs => (a.get bs).map (fun (v,rest) => (some v,rest))
    | _ => none
  ok := by intro v bs; cases v <;> simp [a.ok]

def readN (r : Read α) : Nat → Read (List α)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (v,bs) ← r bs
    let (vs,bs) ← readN r n bs
    return (v::vs,bs)

theorem readN_put (a : Codec α) (xs : List α) (bs : Bytes) :
    readN a.get xs.length (xs.foldr a.put bs) = some (xs,bs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readN,a.ok,ih]

abbrev Small (α : Type) := {xs : List α // xs.length < 2^32}

def counted (a : Codec α) : Codec (Small α) where
  put xs bs := word.put ⟨xs.val.length,xs.property⟩ (xs.val.foldr a.put bs)
  get bs := do
    let (n,bs) ← word.get bs
    let (vs,rest) ← readN a.get n.val bs
    if h : vs.length < 2^32 then return (⟨vs,h⟩,rest) else none
  ok := by rintro ⟨xs,h⟩ bs; simp [word.ok,readN_put,h]

abbrev Decl (α : Type) := Word × α × Option α × Kind
abbrev Trailer (α : Type) := Small (Decl α) × Small α × α × α

def trailer : Codec (Trailer Word) :=
  pair (counted (pair word (pair word (pair (optional word) kind))))
    (pair (counted word) (pair word word))

def magic : Bytes := [80,83,73,67,79,82,69,0,5,0]

def header (bs : Bytes) : Option Bytes :=
  if bs.take magic.length == magic then some (bs.drop magic.length) else none

theorem header_ok (bs : Bytes) : header (magic ++ bs) = some bs := by simp [header]

def writeEnvelope (arity count : Word) (rows : Bytes) (fields : Trailer Word) : Bytes :=
  magic ++ word.put arity (word.put count (rows ++ trailer.put fields []))

def readEnvelope {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K) (start : A)
    (bs : Bytes) : Option (Word × A × List K × Trailer Word) := do
  let bs ← header bs
  let (arity,bs) ← word.get bs
  let (count,bs) ← word.get bs
  let table ← readTable pr api count.val ⟨start,[],bs⟩
  let (fields,tail) ← trailer.get table.unread
  if tail.isEmpty then return (arity,table.arena,table.handles,fields) else none

theorem envelope_decodes {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    (start : A) {rows : List (Bytes × Tree P)} (order : Ordered codec rows)
    (fits : rows.length < 2^32) (room : rows.length ≤ api.room start)
    (arity : Word) (fields : Trailer Word) :
    ∃ arena handles, readEnvelope pr api start
      (writeEnvelope arity ⟨rows.length,fits⟩ (rows.flatMap Prod.fst) fields) =
      some (arity,arena,handles,fields) ∧ Rel api arena handles (rows.map Prod.snd) := by
  obtain ⟨a,hs,r,rel,_,_⟩ := table_decodes pr api order start (trailer.put fields []) room
  exact ⟨a,hs,by simp [readEnvelope,writeEnvelope,header_ok,word.ok,r,trailer.ok],rel⟩

private theorem sameTrees {api : Arena P A K} {a : A} {handles : List K}
    {l r : List (Tree P)} (hl : Rel api a handles l) (hr : Rel api a handles r) : l = r := by
  induction hl generalizing r with
  | nil => cases hr; rfl
  | cons h _ ih =>
    cases hr with
    | cons h' rest => rw [Option.some.inj (h.symm.trans h'), ih rest]

structure Encoding (P : Type) where
  arity : Word
  rows : List (Bytes × Tree P)
  fits : rows.length < 2^32
  fields : Trailer Word

def Encoding.bytes (c : Encoding P) : Bytes :=
  writeEnvelope c.arity ⟨c.rows.length,c.fits⟩ (c.rows.flatMap Prod.fst) c.fields

abbrev Statement (α : Type) := Word × List (Decl α) × List α × α × α

def readDecl (root : α → Option β) (d : Decl α) : Option (Decl β) := do
  let ty ← root d.2.1
  let body ← match d.2.2.1 with
    | none => some none
    | some i => (root i).map some
  return (d.1,ty,body,d.2.2.2)

def resolve (arity : Word) (fields : Trailer α) (root : α → Option β) : Option (Statement β) := do
  let ds ← fields.1.val.mapM (readDecl root)
  let ctx ← fields.2.1.val.mapM root
  let proof ← root fields.2.2.1
  let expected ← root fields.2.2.2
  return (arity,ds,ctx,proof,expected)

def Encoding.statement (c : Encoding P) : Option (Statement (Tree P)) :=
  resolve c.arity c.fields (fun i => (c.rows.map Prod.snd)[i.val]?)

def mapSmall (f : α → β) (xs : Small α) : Small β :=
  ⟨xs.val.map f,by simpa using xs.property⟩

def mapDecl (f : α → β) (d : Decl α) : Decl β :=
  (d.1,f d.2.1,d.2.2.1.map f,d.2.2.2)

def mapFields (f : α → β) (x : Trailer α) : Trailer β :=
  (mapSmall (mapDecl f) x.1,mapSmall f x.2.1,f x.2.2.1,f x.2.2.2)

def roots (x : Trailer α) : List α :=
  x.1.val.flatMap (fun d => d.2.1 :: d.2.2.1.toList) ++ x.2.1.val ++ [x.2.2.1,x.2.2.2]

private theorem readMapped (xs : List α) (f : α → β) (g : β → Option γ) (v : α → γ)
    (h : ∀ x ∈ xs, g (f x) = some (v x)) : (xs.map f).mapM g = some (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem resolve_indexed (arity : Word) (x : Trailer α) (ix : α → Word) (value : α → β)
    (read : Word → Option β) (atRoot : ∀ h ∈ roots x, read (ix h) = some (value h)) :
    resolve arity (mapFields ix x) read =
      some (arity,x.1.val.map (mapDecl value),x.2.1.val.map value,
        value x.2.2.1,value x.2.2.2) := by
  have hd (d : Decl α) (member : d ∈ x.1.val) (h : α) (field : h ∈ d.2.1 :: d.2.2.1.toList) :
      read (ix h) = some (value h) :=
    atRoot h (by simp only [roots,List.mem_append]; exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨d,member,field⟩)))
  have hc := readMapped x.2.1.val ix read value (fun h m => atRoot h (by simp [roots,m]))
  have hp := atRoot x.2.2.1 (by simp [roots])
  have he := atRoot x.2.2.2 (by simp [roots])
  have ds := readMapped x.1.val (mapDecl ix) (readDecl read) (mapDecl value) (by
    rintro ⟨a,t,b,k⟩ m
    have ht := hd _ m t (by simp)
    cases b with
    | none => simp [readDecl,mapDecl,ht]
    | some b =>
      have hb := hd _ m b (by simp)
      simp [readDecl,mapDecl,ht,hb])
  simp only [resolve,mapFields,mapSmall]
  rw [show _ = _ from ds, hc]
  simp [hp,he]

/-- Equal complete bytes identify the ordered semantic declarations, context and both roots
    across two independent writer runs. Unresolvable roots return none. -/
theorem statement_unique {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    (start : A) (x y : Encoding P) (ox : Ordered codec x.rows) (oy : Ordered codec y.rows)
    (rx : x.rows.length ≤ api.room start) (ry : y.rows.length ≤ api.room start)
    (eq : x.bytes = y.bytes) : x.statement = y.statement := by
  obtain ⟨ax,hx,dx,lx⟩ := envelope_decodes pr api start ox x.fits rx x.arity x.fields
  obtain ⟨ay,hy,dy,ly⟩ := envelope_decodes pr api start oy y.fits ry y.arity y.fields
  change readEnvelope pr api start x.bytes = _ at dx
  change readEnvelope pr api start y.bytes = _ at dy
  rw [eq, dy] at dx
  obtain ⟨arity,rfl,rfl,fields⟩ := Prod.mk.inj (Option.some.inj dx) |>.imp_right Prod.mk.inj |>.imp_right (fun p => p.imp_right Prod.mk.inj)
  have trees := sameTrees lx ly
  simp only [Encoding.statement,trees,arity,fields]

/-- Starting from the source handles, the completed writer selects all declaration fields,
    bindings and both certificate roots. It yields an encoding with their original meanings. -/
theorem write_statement [DecidableEq H] (codec : CheckedRows P) (get : H → Node P H)
    (src : H → Tree P) (slots : LiveSlots H)
    (structural : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (legal : ∀ h, codec.legal (get h).payload (get h).children.length)
    (arity : Word) (x : Trailer H)
    (dag : ∀ h ∈ roots x, Acc (fun k p => k ∈ (get p).children) h) :
    ∃ s, ∃ e : Encoding P, Runs (advance codec.codec get src) (emptyWriter,(roots x).map Step.visit) (s,[]) ∧
      e.rows = s.rows ∧ e.arity = arity ∧
      e.fields = mapFields (fun h => ⟨((s.byHandle h).getD 0) % 2^32,Nat.mod_lt _ (by decide)⟩) x ∧
      Ordered codec.codec e.rows ∧
      (∀ h ∈ roots x, ∃ i : Word, s.byHandle h = some i.val) ∧
      e.statement = some (arity,x.1.val.map (mapDecl src),x.2.1.val.map src,
        src x.2.2.1,src x.2.2.2) := by
  obtain ⟨s,run,v,known⟩ := writer_valid codec get src slots structural legal (roots x) dag
  have cap : s.rows.length < 2^32 := by
    have n := v.unique_owners.length_le_of_subset (l₂ := slots.handles) (fun k _ => slots.covers k)
    rw [v.owners_length] at n
    exact Nat.lt_of_le_of_lt n slots.representable
  let ix := fun h => (⟨((s.byHandle h).getD 0) % 2^32,Nat.mod_lt _ (by decide)⟩ : Word)
  have each (h) (m : h ∈ roots x) : s.byHandle h = some (ix h).val ∧
      (s.rows.map Prod.snd)[(ix h).val]? = some (src h) := by
    cases found : s.byHandle h with
    | none => simpa [Knows,found] using known h m
    | some i =>
      have read := v.handle h i found
      have lt : i < s.rows.length := by
        apply Nat.lt_of_not_ge; intro bad
        simp [List.getElem?_eq_none (show (s.rows.map Prod.snd).length ≤ i by simpa using bad)] at read
      have wb := Nat.mod_eq_of_lt (Nat.lt_trans lt cap)
      simp [ix,found,wb,read]
  let e : Encoding P := ⟨arity,s.rows,cap,mapFields ix x⟩
  refine ⟨s,e,run,rfl,rfl,rfl,v.ordered,fun h m => ⟨ix h,(each h m).1⟩,?_⟩
  exact resolve_indexed arity x ix src _ (fun h m => (each h m).2)

#print axioms write_statement
#print axioms envelope_decodes
#print axioms statement_unique
end Omega.KeyFraming
