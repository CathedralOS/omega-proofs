import Plug

namespace Omega.Telescope
open Omega.Dependent

/-- Entries are in the caller's context. Appending an argument supplies the newest binder. -/
inductive Args (n : Nat) : Nat → Type where
  | empty : Args n 0
  | snoc : Args n k → Tm n → Args n (k+1)

def embed (n : Nat) : (k : Nat) → Ren n (n+k)
  | 0 => id
  | k+1 => Fin.succ ∘ embed n k

def simultaneous : {k : Nat} → Args n k → Sub (n+k) n
  | _, .empty => Tm.var
  | _, .snoc xs a => Fin.cases a (simultaneous xs)

def instantiate : {k : Nat} → Args n k → Tm (n+k) → Tm n
  | _, .empty, t => t
  | _, .snoc (k := k) xs a, t => instantiate xs (plug (ren (embed n k) a) t)

private theorem retained (xs : Args n k) (i : Fin n) :
    simultaneous xs (embed n k i) = Tm.var i := by
  induction xs with
  | empty => rfl
  | snoc xs a ih => exact ih

private theorem prelift (xs : Args n k) (a : Tm n) :
    sub (simultaneous xs) (ren (embed n k) a) = a := by
  rw [sub_ren]
  have vars : simultaneous xs ∘ embed n k = Tm.var := funext (retained xs)
  rw [vars,sub_vars]

theorem instantiate_eq_simultaneous (xs : Args n k) (t : Tm (n+k)) :
    instantiate xs t = sub (simultaneous xs) t := by
  induction xs with
  | empty => exact (sub_vars t).symm
  | @snoc k xs a ih =>
    change instantiate xs (sub (one (ren (embed n k) a)) t) = _
    rw [ih, sub_sub]
    congr 1
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact prelift xs a

theorem instantiate_typed (xs : Args n k) {Γ : Ctx (n+k)} {Δ : Ctx n}
    (tOk : HasType u Γ t A) (argsOk : TypedSub u Γ Δ (simultaneous xs)) :
    HasType u Δ (instantiate xs t) (instantiate xs A) := by
  simpa only [instantiate_eq_simultaneous] using substitution tOk (simultaneous xs) Δ argsOk

open Omega.TermSubstitution (Tree encode lift replace)
open Omega.Remap (erase)

def encodedArgs (p : Kind → Level → Nat) : {k : Nat} → Args n k → List Tree
  | _, .empty => []
  | _, .snoc xs a => encode p (erase a) :: encodedArgs p xs

theorem args_length (p) (xs : Args n k) : (encodedArgs p xs).length = k := by
  induction xs <;> simp_all [encodedArgs]

def treeInst : List Tree → Tree → Tree
  | [], body => body
  | a :: xs, body => treeInst xs (replace body 0 (lift a 0 xs.length))

theorem embed_index (k) (i : Fin n) : (embed n k i).val = i.val + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [embed,ih,Nat.add_assoc]

theorem encoded_simultaneous (p) (xs : Args n k) (body : Tm (n+k)) :
    treeInst (encodedArgs p xs) (encode p (erase body)) =
      encode p (erase (sub (simultaneous xs) body)) := by
  rw [← instantiate_eq_simultaneous]
  induction xs with
  | empty => rfl
  | @snoc k xs a ih =>
    simp only [instantiate,encodedArgs,treeInst,args_length]
    rw [← ih, Omega.TermSubstitution.encoded_plug]
    rw [Omega.Remap.erase_shift a (embed n k) 0 k (fun i => by simp [Omega.Remap.shiftedIndex,embed_index]),
        Omega.TermSubstitution.encode_shift]

#print axioms encoded_simultaneous
#print axioms instantiate_eq_simultaneous
#print axioms instantiate_typed
end Omega.Telescope
