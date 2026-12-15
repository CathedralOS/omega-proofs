import PsiSavedOutput

namespace Omega.Synchronization.Compiler.WasmBytes

open SavedOutput

abbrev Bytes := List UInt8

-- A freestanding core module with one () → () function exported as
-- "_start". The fixed prefix contains no imports, memory, or start section.
def header : Bytes :=
  [0,97,115,109,1,0,0,0, 1,4,1,96,0,0, 3,2,1,0,
   7,10,1,6,95,115,116,97,114,116,0,0, 10]

-- Canonical unsigned LEB128 widths for the driver's 4096-byte staging area.
def size (n : Nat) : Bytes :=
  if n < 128 then [n.toUInt8] else [(128 + n % 128).toUInt8, (n / 128).toUInt8]

def envelope (body : Bytes) : Bytes :=
  let payload := [1] ++ size (body.length + 1) ++ [0] ++ body
  header ++ size payload.length ++ payload

-- Parse the lengths, not a search for a code-like byte sequence. Rebuild
-- the entire envelope to check the header, both lengths, function count,
-- zero locals and absence of trailing bytes.
def skipSize : Bytes → Option Bytes
  | b :: rest => if b < 128 then some rest else rest.tail?
  | [] => none

def candidate (image : Bytes) : Option Bytes := do
  let _ :: lengths ← skipSize (image.drop header.length) | none
  let _ :: body ← skipSize lengths | none
  pure body

def unpack (image : Bytes) : Option Bytes :=
  if image.length ≤ 4096 then
    match candidate image with
    | none => none
    | some body => if image = envelope body then some body else none
  else none

theorem exact_image {image body} (h : unpack image = some body) :
    image = envelope body ∧ image.length ≤ 4096 := by
  unfold unpack at h
  repeat' split at h
  all_goals simp_all

-- Signed LEB128, computed modulo 2^64. A tenth group has just one
-- significant bit. Reject overlong, noncanonical and truncated constants.
def readI64 : Nat → Bytes → Option (UInt64 × Bytes)
  | 0, _ | _, [] => none
  | fuel+1, b :: tail => do
    let n := UInt64.ofNat (b.toNat % 128)
    if b < 128 then
      guard (fuel ≠ 0 ∨ b = 0 ∨ b = 127)
      pure (if b < 64 then n else n - 128, tail)
    else
      let c :: _ := tail | none
      guard (¬ ((c = 0 ∧ b < 192) ∨ (c = 127 ∧ b ≥ 192)))
      let (hi, rest) ← readI64 fuel tail
      pure (hi * 128 + n, rest)

def fetch : Bytes → Option (Word × Bytes)
  | 0x42 :: bs => (readI64 10 bs).map fun (v, rest) => (.const v, rest)
  | 0x7c :: bs => some (.add, bs)
  | 0x7d :: bs => some (.sub, bs)
  | 0x7e :: bs => some (.mul, bs)
  | _ => none

-- The source is the closed typed scalar block with its SSA references.
-- Extraction from Psi bytes, uniqueness of SSA definitions and the
-- correctness of the complete synchronization scan are external obligations.
inductive Bin where
  | add | sub | mul

def Bin.word : Bin → Word
  | .add => .add
  | .sub => .sub
  | .mul => .mul

inductive Row where
  | literal (id : Nat) (value : UInt64)
  | binary (id : Nat) (op : Bin) (left right : Nat)

def Row.word : Row → Word
  | .literal _ v => .const v
  | .binary _ op _ _ => op.word

structure Source where
  entry : Nat
  code : List Row
  result : Option Nat

def project : Operation → Option Word
  | .word w => some w
  | _ => none

def unitExit : Bytes := [0x0f, 0x0b]
def wordExit : Bytes := [0x42,0, 0x52, 4,0x40, 0,0x0b,0x0b]

-- Only the checker reads both programs. It checks SSA operands at each
-- step and compares the actual decoded constant, including all 64 bits.
def check (ret : Option Nat) : List Row → List Nat → Bytes → Bool
  | [], ids, bs => match ret with
    | none => decide (ids = [] ∧ bs = unitExit)
    | some id => decide (ids = [id] ∧ bs = wordExit)
  | r :: rs, ids, bs =>
    match fetch bs with
    | none => false
    | some (op, tail) =>
      decide (op = r.word) && match r with
      | .literal id _ => check ret rs (id :: ids) tail
      | .binary id _ left right => match ids with
        | y :: x :: rest => decide (x = left ∧ y = right) && check ret rs (id :: rest) tail
        | _ => false

def validate (p : Input) (s : Source) (image : Bytes) : Bool :=
  (select .wasm32 p).isSome &&
  decide (p.entry = some s.entry ∧ p.body.map project = s.code.map (some ∘ Row.word) ∧
          p.returnsWord = s.result.isSome ∧ s.code.length ≤ 256) &&
  match unpack image with
  | none => false
  | some bs => check s.result s.code [] bs

inductive Exit where
  | normal | trap
  deriving DecidableEq

abbrev Stack := List (Nat × UInt64)

inductive Psi where
  | run (code : List Row) (values : Stack)
  | halt (out : Exit)

def arithmetic : Bin → UInt64 → UInt64 → UInt64
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def result (x : UInt64) : Exit := if x = 0 then .normal else .trap

def sourceStep (ret : Option Nat) : Psi → Option Psi
  | .run [] [] => if ret = none then some (.halt .normal) else none
  | .run [] [(id, x)] => if ret = some id then some (.halt (result x)) else none
  | .run (.literal id v :: rs) st => some (.run rs ((id, v) :: st))
  | .run (.binary id op left right :: rs) ((y,b) :: (x,a) :: st) =>
    if x = left ∧ y = right then some (.run rs ((id, arithmetic op a b) :: st)) else none
  | _ => none

inductive Machine where
  | run (unread : Bytes) (values : List UInt64)
  | halt (out : Exit)
  deriving DecidableEq

-- The target transition reads only the unread bytes and value stack.
-- Unknown instructions and invalid stacks get stuck. A deliberate
-- unreachable instruction in the nonzero exit branch is an explicit trap.
def payload (w : Word) (tail : Bytes) (st : List UInt64) : Option Machine :=
  match w, st with
  | .const v, xs => some (.run tail (v :: xs))
  | .add, b :: a :: xs => some (.run tail ((a+b) :: xs))
  | .sub, b :: a :: xs => some (.run tail ((a-b) :: xs))
  | .mul, b :: a :: xs => some (.run tail ((a*b) :: xs))
  | _, _ => none

def control : Bytes → List UInt64 → Option Machine
  | [0x0f,0x0b], [] => some (.halt .normal)
  | 0x52 :: bs, b :: a :: xs => some (.run bs ((if a = b then 0 else 1) :: xs))
  | [4,0x40,0,0x0b,0x0b], [cond] =>
    some (.run (if cond = 0 then [0x0b] else [0,0x0b,0x0b]) [])
  | [0,0x0b,0x0b], [] => some (.halt .trap)
  | [0x0b], [] => some (.halt .normal)
  | _, _ => none

def step : Machine → Option Machine
  | .halt _ => none
  | .run bs st => match fetch bs with
    | some (w, tail) => payload w tail st
    | none => control bs st

inductive Related (ret : Option Nat) : Psi → Machine → Prop where
  | active {rs st bs} : check ret rs (st.map Prod.fst) bs = true →
      Related ret (.run rs st) (.run bs (st.map Prod.snd))
  | compare (x : UInt64) :
      Related ret (.halt (result x)) (.run [0x52,4,0x40,0,11,11] [0,x])
  | branch (x : UInt64) :
      Related ret (.halt (result x)) (.run [4,0x40,0,11,11] [if x = 0 then 0 else 1])
  | finish : Related ret (.halt .normal) (.run [11] [])
  | trap : Related ret (.halt .trap) (.run [0,11,11] [])
  | halted (out : Exit) : Related ret (.halt out) (.halt out)

variable {ret : Option Nat} {p : Psi} {m : Machine}

-- One instruction of the independently decoded machine either follows
-- a source step or drains the fixed exit sequence after source completion.
def Advances (ret : Option Nat) (p : Psi) (m : Machine) : Prop :=
  ∃ p' m', step m = some m' ∧
    (sourceStep ret p = some p' ∨ (p' = p ∧ ∃ out, p = .halt out)) ∧ Related ret p' m'

private theorem active_progress {rs : List Row} {st : Stack} {bs : Bytes}
    (ok : check ret rs (st.map Prod.fst) bs = true) :
    Advances ret (.run rs st) (.run bs (st.map Prod.snd)) := by
  cases rs with
  | nil =>
    cases ret with
    | none =>
      simp [check] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨.halt .normal, .halt .normal, rfl, .inl rfl, .halted _⟩
    | some id =>
      cases st with
      | nil => simp [check] at ok
      | cons pair rest =>
        rcases pair with ⟨name, x⟩
        simp [check] at ok
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ok
        exact ⟨.halt (result x), _, rfl, .inl (by simp [sourceStep]), .compare x⟩
  | cons r rs =>
    cases f : fetch bs with
    | none => simp [check, f] at ok
    | some pair =>
      rcases pair with ⟨w, tail⟩
      cases r with
      | literal id v =>
        simp [check, f, Row.word] at ok
        obtain ⟨same, rest⟩ := ok
        have exactWord := of_decide_eq_true same
        rw [exactWord] at f
        refine ⟨.run rs ((id,v) :: st), .run tail (v :: st.map Prod.snd), ?_, .inl rfl, .active (rs := rs) (st := (id,v) :: st) (bs := tail) rest⟩
        rw [step, f]; rfl
      | binary id op left right =>
        rcases st with _ | ⟨⟨y,b⟩, _ | ⟨⟨x,a⟩, st⟩⟩
        · simp [check, f] at ok
        · simp [check, f] at ok
        simp [check, f, Row.word] at ok
        obtain ⟨same, ⟨rfl, rfl⟩, rest⟩ := ok
        have exactWord := of_decide_eq_true same
        rw [exactWord] at f
        refine ⟨.run rs ((id, arithmetic op a b) :: st),
          .run tail (arithmetic op a b :: st.map Prod.snd), ?_, .inl ?_, .active (rs := rs) (st := (id,arithmetic op a b) :: st) (bs := tail) rest⟩
        · rw [step, f]; cases op <;> rfl
        · simp [sourceStep]

theorem step_refines (inv : Related ret p m) :
    (∃ out, p = .halt out ∧ m = .halt out) ∨ Advances ret p m := by
  cases inv with
  | active ok => exact .inr (active_progress ok)
  | compare x => exact .inr ⟨_, _, rfl, .inr ⟨rfl, _, rfl⟩, .branch x⟩
  | branch x =>
    by_cases h : x = 0
    · subst x
      exact .inr ⟨_, _, rfl, .inr ⟨rfl, _, rfl⟩, .finish⟩
    · simp only [result, h, ite_false]
      exact .inr ⟨_, _, rfl, .inr ⟨rfl, _, rfl⟩, .trap⟩
  | finish => exact .inr ⟨_, _, rfl, .inr ⟨rfl, _, rfl⟩, .halted _⟩
  | trap => exact .inr ⟨_, _, rfl, .inr ⟨rfl, _, rfl⟩, .halted _⟩
  | halted out => exact .inl ⟨out, rfl, rfl⟩

inductive Reach {α : Type} (tick : α → Option α) (start : α) : α → Prop where
  | refl : Reach tick start start
  | next {a b} : Reach tick start a → tick a = some b → Reach tick start b

theorem all_steps {src : Psi} {start : Machine} (init : Related ret src start)
    (path : Reach step start m) :
    ∃ p, Reach (sourceStep ret) src p ∧ Related ret p m := by
  induction path with
  | refl => exact ⟨_, .refl, init⟩
  | next _ moved ih =>
    obtain ⟨p, trace, inv⟩ := ih
    rcases step_refines inv with ⟨_, _, terminal⟩ | ⟨p', m', next, followed, related⟩
    · rw [terminal] at moved
      contradiction
    · cases Option.some.inj (next.symm.trans moved)
      rcases followed with h | ⟨rfl, _⟩
      · exact ⟨p', .next trace h, related⟩
      · exact ⟨_, trace, related⟩

-- A syntactically valid module can still get stuck. This is precisely
-- the case excluded by checking the entire body against the source.
def Stuck (m : Machine) : Prop :=
  (∃ bs vs, m = .run bs vs) ∧ step m = none

theorem source_bound {input : Input} {s : Source} {image : Bytes}
    (ok : validate input s image = true) :
    select .wasm32 input = some input ∧ input.entry = some s.entry ∧
    input.body.map project = s.code.map (some ∘ Row.word) ∧
    input.returnsWord = s.result.isSome ∧ s.code.length ≤ 256 := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨sel, same⟩, _⟩ := ok
  refine ⟨?_, same⟩
  cases h : select .wasm32 input with
  | none => simp [h] at sel
  | some q => exact congrArg some (admitted h).1

theorem run_safe {input : Input} {s : Source} {image : Bytes}
    (ok : validate input s image = true) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness (rows input) blocked ∧
    ∃ body, unpack image = some body ∧ image = envelope body ∧
      ∀ m, Reach step (.run body []) m →
        ¬ Stuck m ∧ ∃ p, Reach (sourceStep s.result) (.run s.code []) p ∧
          Related s.result p m ∧ ∀ out, m = .halt out → p = .halt out := by
  unfold validate at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨sel, _⟩, valid⟩ := ok
  cases h : select .wasm32 input with
  | none => simp [h] at sel
  | some q =>
    obtain ⟨rfl, _⟩ := admitted h
    refine ⟨no_blocked_group h blocked, ?_⟩
    cases hi : unpack image with
    | none => simp [hi] at valid
    | some body =>
      rw [hi] at valid
      refine ⟨body, rfl, (exact_image hi).1, ?_⟩
      intro target path
      have init : Related s.result (.run s.code []) (.run body []) := .active valid
      obtain ⟨source, history, inv⟩ := all_steps init path
      refine ⟨?_, source, history, inv, ?_⟩
      · rintro ⟨⟨_,_,rfl⟩, failed⟩
        rcases step_refines inv with ⟨_,_,impossible⟩ | ⟨_,_,progress,_⟩
        · contradiction
        · rw [failed] at progress
          contradiction
      · intro out terminal
        subst target
        cases inv
        rfl

#print axioms exact_image
#print axioms step_refines
#print axioms all_steps
#print axioms source_bound
#print axioms run_safe

end Omega.Synchronization.Compiler.WasmBytes
