import Init

namespace Omega.BinderSemantics

universe u
variable {F : Nat → Type} {V : Type u}

inductive Ty (F : Nat → Type) : Nat → Type where
  | leaf : F n → Ty F n
  | pi : Ty F n → Ty F (n+1) → Ty F n
  | sigma : Ty F n → Ty F (n+1) → Ty F n

inductive Ctx (F : Nat → Type) : Nat → Type where
  | empty : Ctx F 0
  | extend : Ctx F n → Ty F n → Ctx F (n+1)

abbrev Env (V : Type u) (n : Nat) := Fin n → V
def push (ρ : Env V n) (x : V) : Env V (n+1) := Fin.cases x ρ
def tail (ρ : Env V (n+1)) : Env V n := fun i => ρ i.succ

structure Model (V : Type u) where
  isFunction : V → Prop
  apply : V → V → Option V
  pair : V → V → V

abbrev Prim (F : Nat → Type) (V : Type u) := ∀ {n}, F n → Env V n → V → Prop

def Mem (m : Model V) (d : Prim F V) : Ty F n → Env V n → V → Prop
  | .leaf t, ρ, x => d t ρ x
  | .pi A B, ρ, f => m.isFunction f ∧ ∀ a, Mem m d A ρ a →
      ∃ b, m.apply f a = some b ∧ Mem m d B (push ρ a) b
  | .sigma A B, ρ, v => ∃ a b, v = m.pair a b ∧ Mem m d A ρ a ∧ Mem m d B (push ρ a) b

def Valid (m : Model V) (d : Prim F V) : Ctx F n → Env V n → Prop
  | .empty, _ => True
  | .extend Γ A, ρ => Valid m d Γ (tail ρ) ∧ Mem m d A (tail ρ) (ρ 0)

def SemEq (m : Model V) (d : Prim F V) (Γ : Ctx F n) (A C : Ty F n) :=
  ∀ ρ, Valid m d Γ ρ → ∀ v, Mem m d A ρ v ↔ Mem m d C ρ v

variable {m : Model V} {d : Prim F V} {Γ : Ctx F n} {A C : Ty F n} {B D : Ty F (n+1)}

theorem extend_eq (h : SemEq m d Γ A C) (ρ : Env V (n+1)) :
    Valid m d (.extend Γ A) ρ ↔ Valid m d (.extend Γ C) ρ :=
  ⟨fun ⟨hg, ha⟩ => ⟨hg, (h _ hg _).mp ha⟩, fun ⟨hg, hc⟩ => ⟨hg, (h _ hg _).mpr hc⟩⟩

theorem pi_congr (dom : SemEq m d Γ A C) (cod : SemEq m d (.extend Γ A) B D) :
    SemEq m d Γ (.pi A B) (.pi C D) := by
  intro ρ hρ f
  constructor
  · rintro ⟨hf, run⟩
    refine ⟨hf, fun a hc => ?_⟩
    have ha := (dom ρ hρ a).mpr hc
    obtain ⟨b, hab, hb⟩ := run a ha
    exact ⟨b, hab, (cod (push ρ a) ⟨hρ, ha⟩ b).mp hb⟩
  · rintro ⟨hf, run⟩
    refine ⟨hf, fun a ha => ?_⟩
    obtain ⟨b, hab, hd⟩ := run a ((dom ρ hρ a).mp ha)
    exact ⟨b, hab, (cod (push ρ a) ⟨hρ, ha⟩ b).mpr hd⟩

theorem sigma_congr (dom : SemEq m d Γ A C) (cod : SemEq m d (.extend Γ A) B D) :
    SemEq m d Γ (.sigma A B) (.sigma C D) := by
  intro ρ hρ v
  constructor
  · rintro ⟨a, b, hv, ha, hb⟩
    exact ⟨a, b, hv, (dom ρ hρ a).mp ha, (cod (push ρ a) ⟨hρ, ha⟩ b).mp hb⟩
  · rintro ⟨a, b, hv, hc, hd⟩
    have ha := (dom ρ hρ a).mpr hc
    exact ⟨a, b, hv, ha, (cod (push ρ a) ⟨hρ, ha⟩ b).mpr hd⟩

abbrev Rel (F : Nat → Type) := ∀ {n}, Ctx F n → F n → F n → Prop

inductive Converts (r : Rel F) : {k : Nat} → Ctx F k → Ty F k → Ty F k → Prop where
  | leaf {G : Ctx F k} {a c : F k} : r G a c → Converts r G (.leaf a) (.leaf c)
  | pi {G : Ctx F k} {a c : Ty F k} {b e : Ty F (k+1)} :
      Converts r G a c → Converts r (.extend G a) b e → Converts r G (.pi a b) (.pi c e)
  | sigma {G : Ctx F k} {a c : Ty F k} {b e : Ty F (k+1)} :
      Converts r G a c → Converts r (.extend G a) b e → Converts r G (.sigma a b) (.sigma c e)

def LeafSound (r : Rel F) (m : Model V) (d : Prim F V) :=
  ∀ {n} (Γ : Ctx F n) a c, r Γ a c → SemEq m d Γ (.leaf a) (.leaf c)

theorem nested_sound {r : Rel F} (leaf : LeafSound r m d) (pr : Converts r Γ A C) :
    SemEq m d Γ A C := by
  induction pr with
  | leaf h => exact leaf _ _ _ h
  | pi _ _ ihDom ihCod => exact pi_congr ihDom ihCod
  | sigma _ _ ihDom ihCod => exact sigma_congr ihDom ihCod

abbrev PiSpace (P : V → Prop) (Q : V → V → Prop) :=
  (x : Subtype P) → Subtype (Q x.val)
abbrev SigmaSpace (P : V → Prop) (Q : V → V → Prop) :=
  (x : Subtype P) × Subtype (Q x.val)

theorem spaces_equal {P R : V → Prop} {Q S : V → V → Prop}
    (dom : ∀ x, P x ↔ R x) (cod : ∀ x, P x → ∀ y, Q x y ↔ S x y) :
    PiSpace P Q = PiSpace R S ∧ SigmaSpace P Q = SigmaSpace R S := by
  have eqDom : P = R := funext fun x => propext (dom x)
  subst R
  have eqFamily : (fun x : Subtype P => Subtype (Q x.val)) =
      (fun x : Subtype P => Subtype (S x.val)) :=
    funext fun x => congrArg Subtype (funext fun y => propext (cod x.val x.property y))
  exact ⟨congrArg (fun (f : Subtype P → Type u) => (x : Subtype P) → f x) eqFamily,
         congrArg Sigma eqFamily⟩

theorem nested_spaces {r : Rel F} (leaf : LeafSound r m d)
    (dom : Converts r Γ A C) (cod : Converts r (.extend Γ A) B D)
    (ρ : Env V n) (hρ : Valid m d Γ ρ) :
    PiSpace (Mem m d A ρ) (fun a => Mem m d B (push ρ a)) =
      PiSpace (Mem m d C ρ) (fun a => Mem m d D (push ρ a)) ∧
    SigmaSpace (Mem m d A ρ) (fun a => Mem m d B (push ρ a)) =
      SigmaSpace (Mem m d C ρ) (fun a => Mem m d D (push ρ a)) :=
  spaces_equal (nested_sound leaf dom ρ hρ) (fun a ha => nested_sound leaf cod (push ρ a) ⟨hρ, ha⟩)

abbrev LeafCheck (F : Nat → Type) := ∀ {n}, Ctx F n → F n → F n → Bool

def check (lc : LeafCheck F) {k : Nat} (Γ : Ctx F k) (L R : Ty F k) : Bool :=
  match L, R with
  | .leaf a, .leaf c => lc Γ a c
  | .pi a b, .pi c e
  | .sigma a b, .sigma c e => check lc Γ a c && check lc (.extend Γ a) b e
  | _, _ => false

abbrev Accepts (lc : LeafCheck F) : Rel F := fun Γ a c => lc Γ a c = true

theorem check_derives {lc : LeafCheck F} {L R : Ty F n} (ok : check lc Γ L R = true) :
    Converts (Accepts lc) Γ L R := by
  induction L with
  | leaf a =>
    cases R <;> simp [check] at ok
    exact .leaf ok
  | pi a b iha ihb =>
    cases R <;> simp [check] at ok
    exact .pi (iha ok.1) (ihb ok.2)
  | sigma a b iha ihb =>
    cases R <;> simp [check] at ok
    exact .sigma (iha ok.1) (ihb ok.2)

theorem derives_check {lc : LeafCheck F} (h : Converts (Accepts lc) Γ A C) :
    check lc Γ A C = true := by
  induction h with
  | leaf ok => exact ok
  | pi _ _ ha hb => simp [check, ha, hb]
  | sigma _ _ ha hb => simp [check, ha, hb]

theorem check_sound {lc : LeafCheck F} (leaf : LeafSound (Accepts lc) m d)
    (ok : check lc Γ A C = true) : SemEq m d Γ A C :=
  nested_sound leaf (check_derives ok)

namespace Example

inductive Atom (k : Nat) where
  | any | zero | zeroAlias | ref (i : Fin k)

inductive Value where
  | num (i : Nat) | identity | constFn (v : Value) | pair (a b : Value)
  deriving DecidableEq

def model : Model Value where
  isFunction := fun f => match f with
    | .identity | .constFn _ => True
    | _ => False
  apply := fun f a => match f with
    | .identity => some a
    | .constFn v => some v
    | _ => none
  pair := Value.pair

def atomDenote : Prim Atom Value := fun t ρ x =>
  match t with
  | .any => True
  | .zero | .zeroAlias => x = .num 0
  | .ref i => x = ρ i

def lastIsZero : {k : Nat} → Ctx Atom k → Bool
  | _, .extend _ (.leaf .zero) => true
  | _, _ => false

def leafCheck : LeafCheck Atom := fun G a c =>
  match a, c with
  | .any, .any | .zero, .zero | .zeroAlias, .zeroAlias | .zero, .zeroAlias => true
  | .zeroAlias, .zero => lastIsZero G
  | .ref i, .ref j => decide (i = j)
  | _, _ => false

theorem leaf_sound : LeafSound (Accepts leafCheck) model atomDenote := by
  intro k G a c h ρ _ x
  cases a <;> cases c <;> simp_all [Accepts, leafCheck, Mem, atomDenote]

-- The child checker inspects the precise outer binder even beneath a Sigma.
def mixed (a : Atom 0) (b : Atom 1) : Ty Atom 0 :=
  .pi (.leaf a) (.sigma (.leaf b) (.leaf (.ref 1)))

theorem checked_mixed : check leafCheck .empty (mixed .zero .zeroAlias) (mixed .zeroAlias .zero) = true := rfl

theorem mixed_spaces_match :
    SemEq model atomDenote .empty (mixed .zero .zeroAlias) (mixed .zeroAlias .zero) :=
  check_sound leaf_sound checked_mixed

def diagonal : Ty Atom 0 := .sigma (.leaf .any) (.leaf (.ref 0))
def returnOuter : Ty Atom 0 := .sigma (.leaf .any) (.pi (.leaf .any) (.leaf (.ref 1)))
def env0 : Env Value 0 := Fin.elim0

theorem local_family_equality :
    SemEq model atomDenote (.extend .empty (.leaf .zero)) (.leaf (.ref 0)) (.leaf .zero) ∧
    ¬ SemEq model atomDenote (.extend .empty (.leaf .any)) (.leaf (.ref 0)) (.leaf .zero) := by
  constructor
  · intro ρ hρ x
    change x = ρ 0 ↔ x = .num 0
    have h : ρ 0 = .num 0 := hρ.2
    rw [h]
  · intro h
    have impossible : Value.num 1 = .num 0 :=
      (h (push env0 (.num 1)) ⟨trivial, trivial⟩ (.num 1)).mp rfl
    cases impossible

theorem diagonal_example :
    Mem model atomDenote diagonal env0 (.pair (.num 1) (.num 1)) ∧
    ¬ Mem model atomDenote diagonal env0 (.pair (.num 1) (.num 0)) := by
  constructor
  · exact ⟨_, _, rfl, trivial, rfl⟩
  · rintro ⟨a, b, h, _, hb⟩
    cases h
    cases hb

theorem capture_example :
    Mem model atomDenote returnOuter env0 (.pair (.num 1) (.constFn (.num 1))) ∧
    ¬ Mem model atomDenote returnOuter env0 (.pair (.num 1) .identity) := by
  constructor
  · exact ⟨_, _, rfl, trivial, trivial, fun _ _ => ⟨_, rfl, rfl⟩⟩
  · rintro ⟨a, f, h, _, _, run⟩
    cases h
    obtain ⟨v, hv, eqOuter⟩ := run (.num 0) trivial
    cases hv
    cases eqOuter

theorem mismatch_refused : check leafCheck .empty diagonal returnOuter = false := rfl

def allPi : Ty Atom 0 := .pi (.leaf .any) (.leaf .any)
theorem changed_domain_refused :
    check leafCheck .empty allPi (.pi (.leaf .zero) (.leaf .any)) = false := rfl
theorem changed_codomain_refused :
    check leafCheck .empty allPi (.pi (.leaf .any) (.leaf .zero)) = false := rfl
theorem crossed_binders_refused :
    check leafCheck .empty allPi (.sigma (.leaf .any) (.leaf .any)) = false := rfl

end Example

#print axioms Example.leaf_sound
#print axioms Example.checked_mixed
#print axioms Example.mixed_spaces_match
#print axioms Example.diagonal_example
#print axioms Example.local_family_equality
#print axioms Example.capture_example
#print axioms Example.mismatch_refused
#print axioms Example.changed_domain_refused
#print axioms Example.changed_codomain_refused
#print axioms Example.crossed_binders_refused
#print axioms extend_eq
#print axioms nested_sound
#print axioms nested_spaces
#print axioms check_derives
#print axioms derives_check
#print axioms check_sound
end Omega.BinderSemantics
