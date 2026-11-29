import Physical

namespace Omega.ParametricConstant
open Omega.Dependent

-- A formal universe parameter names a slot in this declaration's telescope.
inductive ULevel (u : Nat) where
  | lit (i : Nat) | param (i : Fin u) | next (l : ULevel u) | join (l r : ULevel u)

def ULevel.erase : ULevel u → Level
  | .lit n => .lit n | .param i => .param i.val
  | .next x => .next x.erase | .join x y => .join x.erase y.erase

def ULevel.read (l : Level) (ok : l.Scoped u) : ULevel u :=
  match l with
  | .lit n => .lit n | .param i => .param ⟨i, ok⟩
  | .next x => .next (read x ok)
  | .join x y => .join (read x ok.1) (read y ok.2)

@[simp] theorem ULevel.erase_read (l : Level) (ok : l.Scoped u) :
    (ULevel.read l ok).erase = l := by
  induction l with
  | lit | param => rfl
  | next x ih => exact congrArg Level.next (ih ok)
  | join x y ih jh => simp only [ULevel.read, ULevel.erase, ih ok.1, jh ok.2]

def ULevel.substitute (env : Fin u → ULevel v) : ULevel u → ULevel v
  | .lit n => .lit n | .param i => env i
  | .next x => .next (x.substitute env) | .join x y => .join (x.substitute env) (y.substitute env)

abbrev ArgumentsAgree (env : Fin u → ULevel v) (raw : List Level) :=
  ∀ i, raw[i.val]? = some (env i).erase

theorem level_substitution (env : Fin u → ULevel v) (args : ArgumentsAgree env raw)
    (x : ULevel u) : (x.substitute env).erase = Physical.replace raw x.erase := by
  induction x <;> simp_all [ULevel.substitute, ULevel.erase, Physical.replace]

-- A term variable is bound at its exact local depth. Universe arguments may themselves
-- mention caller parameters, including the arguments of a constant inside a scheme.
inductive Term (u : Nat) : Nat → Type where
  | var (i : Fin d) : Term u d
  | sort (kind : Kind) (level : ULevel u) : Term u d
  | const (ordinal : Nat) (args : List (ULevel u)) : Term u d
  | form (s : Shape) (children : (i : Fin s.binders.length) → Term u (d + s.binders[i])) : Term u d

def Term.erase : Term u d → Tree
  | .var i => .leaf (.variable i.val)
  | .sort k l => .leaf (.universe k l.erase)
  | .const id ls => .leaf (.global id (ls.map ULevel.erase))
  | .form s children => .node s.label s.binders (fun i => (children i).erase)

-- Stored types start at zero term depth. Extending the outside context leaves every
-- internally bound variable at the same de Bruijn index.
def Term.substitute (env : Fin u → ULevel v) (extend : d ≤ e) : Term u d → Term v e
  | .var i => .var (i.castLE extend)
  | .sort k l => .sort k (l.substitute env)
  | .const id ls => .const id (ls.map (ULevel.substitute env))
  | .form s children => .form s (fun i => (children i).substitute env (Nat.add_le_add_right extend _))

theorem physical_leaf (l : Label) (args : List Level) :
    Physical.instantiate args (.leaf l) = .leaf (Physical.replaceLabel args l) := by
  simp only [Tree.leaf, Physical.instantiate]
  congr 1
  funext i
  exact i.elim0

theorem shape_unaffected (s : Shape) (args : List Level) :
    Physical.replaceLabel args s.label = s.label := by cases s <;> rfl

theorem term_substitution (env : Fin u → ULevel v) (args : ArgumentsAgree env raw)
    (t : Term u d) (extend : d ≤ e) :
    (t.substitute env extend).erase = Physical.instantiate raw t.erase := by
  induction t generalizing e with
  | var => simp [Term.substitute, Term.erase, physical_leaf, Physical.replaceLabel]
  | sort k l =>
    cases k <;> simp [Term.substitute, Term.erase, physical_leaf, Physical.replaceLabel, level_substitution env args]
  | const id ls =>
    simp only [Term.substitute, Term.erase, physical_leaf, Physical.replaceLabel, List.map_map]
    congr 2
    exact List.map_congr_left (fun a _ => level_substitution env args a)
  | form s children ih =>
    simp only [Term.substitute, Term.erase, Physical.instantiate, shape_unaffected]
    congr 1
    funext i
    exact ih i _

structure Scheme where
  arity : Nat
  type : Term arity 0

abbrev Signature := Nat → Option Scheme

inductive HasConstantType (sig : Signature) (u d : Nat) : Term u d → Term u d → Prop where
  | lookup {id : Nat} {scheme : Scheme} (found : sig id = some scheme) (actual : Fin scheme.arity → ULevel u) :
    HasConstantType sig u d (.const id (List.ofFn actual)) (scheme.type.substitute actual (Nat.zero_le d))

-- The physical result, arity and argument bounds are supplied by represented_constant_write.
-- The signature interpretation relates the selected physical declaration to its scheme.
theorem returned_constant_type {H : Type} (sig : Signature) (u d id : Nat)
    (before after : H → Tree) (query stored result : H) (raw : List Level) (scheme : Scheme)
    (found : sig id = some scheme) (queryRead : before query = .leaf (.global id raw))
    (storedRead : before stored = scheme.type.erase) (arity : raw.length = scheme.arity)
    (inScope : ∀ i : Fin raw.length, (raw[i]).Scoped u)
    (resultRead : after result = Physical.instantiate raw (before stored)) :
    ∃ t ty : Term u d, before query = t.erase ∧ after result = ty.erase ∧ HasConstantType sig u d t ty := by
  let ix (i : Fin scheme.arity) : Fin raw.length := i.cast arity.symm
  let env (i : Fin scheme.arity) := ULevel.read (raw[ix i]) (inScope (ix i))
  have agree : ArgumentsAgree env raw := by
    intro i
    simp only [env, ULevel.erase_read]
    exact List.getElem?_eq_getElem (ix i).isLt
  have original : (List.ofFn env).map ULevel.erase = raw := by
    apply List.ext_getElem
    · simp [arity]
    · intro i a b
      simp [env, ix]
  refine ⟨.const id (List.ofFn env), scheme.type.substitute env (Nat.zero_le d), ?_, ?_, .lookup found env⟩
  · simpa [Term.erase, original] using queryRead
  · rw [resultRead, storedRead, term_substitution env agree]

-- Each selected row must describe its independently scoped, closed declaration type.
-- This is the signature-interpretation premise; leaf synthesis alone cannot establish it.
def Interprets {H : Type} (sig : Signature) (decls : List (Declaration H)) (before : H → Tree) :=
  ∀ id row, decls[id]? = some row →
    ∃ scheme, sig id = some scheme ∧ row.arity = scheme.arity ∧ before row.type = scheme.type.erase

theorem inferred_constant {H : Type} (sig : Signature) (decls : List (Declaration H))
    (before after : H → Tree) (query result : H) (caller depth : Nat)
    (meaning : Interprets sig decls before) (write : Returned before after decls query result caller) :
    ∃ t ty : Term caller depth, before query = t.erase ∧ after result = ty.erase ∧
      HasConstantType sig caller depth t ty := by
  obtain ⟨scheme, found, sameArity, stored⟩ :=
    meaning write.id.val decls[write.id] (List.getElem?_eq_getElem write.id.isLt)
  exact returned_constant_type sig caller depth write.id.val before after query decls[write.id].type
    result write.args scheme found write.queryRead stored (write.arity.trans sameArity) write.inScope write.resultRead

#print axioms level_substitution
#print axioms term_substitution
#print axioms inferred_constant
end Omega.ParametricConstant
