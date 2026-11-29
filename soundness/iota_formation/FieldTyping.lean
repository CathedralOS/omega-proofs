import Methods
import Transport

namespace Omega.IotaFormation.Minor
open Omega.Dependent Omega.IotaFormation.Transport

def moveGlobals (ρ : Ren n m) (g : Globals n) : Globals m := fun d ls => (g d ls).map (ren ρ)

private theorem move_under (ρ : Ren n m) (g : Globals n) :
    weaken (moveGlobals ρ g) = moveGlobals (upR ρ) (weaken g) := by
  funext d ls
  change ((g d ls).map (ren ρ)).map wk = ((g d ls).map wk).map (ren (upR ρ))
  cases h : g d ls with
  | none => rfl
  | some t =>
    change some (ren Fin.succ (ren ρ t)) = some (ren (upR ρ) (ren Fin.succ t))
    rw [ren_ren,ren_ren]
    rfl

private theorem next_index (ρ : Ren n m) (cut byN : Nat)
    (acts : ∀ i, (ρ i).val = shiftIndex cut byN i.val) (i : Fin (n+1)) :
    (upR ρ i).val = shiftIndex (cut+1) byN i.val := by
  refine Fin.cases (by simp [upR,shiftIndex]) (fun j => ?_) i
  change (ρ j).val+1 = shiftIndex (cut+1) byN (j.val+1)
  rw [acts]
  simp only [shiftIndex]
  split <;> split <;> omega

theorem decode_shift (raw : Raw) (g : Globals n) (ρ : Ren n m) (cut byN : Nat)
    (acts : ∀ i, (ρ i).val = shiftIndex cut byN i.val) (read : decode g raw = some t) :
    decode (moveGlobals ρ g) (shift raw cut byN) = some (ren ρ t) := by
  induction raw generalizing n m cut with
  | var i =>
    by_cases hi : i < n
    · simp [decode,hi] at read
      subst t
      have eq := acts ⟨i,hi⟩
      change (ρ ⟨i,hi⟩).val = (if i < cut then i else i+byN) at eq
      simp [shift, decode, ← eq, ren]
    · simp [decode,hi] at read
  | global d ls =>
    change g d ls = some t at read
    simp [shift,decode,moveGlobals,read]
  | univ k l => cases Option.some.inj read; rfl
  | app f a ihf iha =>
    cases hf : decode g f <;> cases ha : decode g a <;> simp [decode,hf,ha] at read
    subst t
    simp [shift,decode,ren,ihf _ ρ _ acts hf,iha _ ρ _ acts ha]
  | pi a b iha ihb | lam a b iha ihb =>
    cases ha : decode g a <;> cases hb : decode (weaken g) b <;> simp [decode,ha,hb] at read
    subst t
    simp [shift,decode,ren,iha _ ρ _ acts ha,move_under,
      ihb _ (upR ρ) _ (next_index ρ cut byN acts) hb]

-- The generated field domain can use all parameters and strictly earlier
-- fields. The new motives and methods go in between those two groups.
theorem field_domain_sorted (Γ : Ctx n) (extra : Tel n (nm+c)) (prior : Tel n j)
    (g : Globals (n+j)) (r : Raw) (source : Sorted u g (prior.context Γ) r)
    (jFits : j < 2^32) (extraFits : nm+c < 2^32) :
    Sorted u (moveGlobals (underN (bump n (nm+c)) j) g)
      ((prior.map (bump n (nm+c))).context (extra.context Γ))
      (shift r (word j) (word (nm+c))) := by
  obtain ⟨t,k,l,read,typed⟩ := source
  simp only [word,Nat.mod_eq_of_lt jFits,Nat.mod_eq_of_lt extraFits]
  exact ⟨_,k,l,decode_shift _ _ _ _ _ (index_insert n (nm+c) j) read,single_typed Γ extra prior typed⟩

theorem generated_field (ctor : Ctor) (j : Nat) (valid : j < ctor.fields.length)
    (Γ : Ctx n) (extra : Tel n (nm+c)) (prior : Tel n j) (g : Globals (n+j))
    (source : Sorted u g (prior.context Γ) ctor.fields[j]) (jFits : j < 2^32)
    (extraFits : nm+c < 2^32) :
    ∃ raw, (fieldDomains nm c ctor)[j]? = some raw ∧
      Sorted u (moveGlobals (underN (bump n (nm+c)) j) g)
        ((prior.map (bump n (nm+c))).context (extra.context Γ)) raw := by
  refine ⟨_,?_,field_domain_sorted _ _ _ _ _ source jFits extraFits⟩
  simp [fieldDomains,valid]

-- Each IH binder domain retains its earlier local arguments while two
-- different groups are inserted around the preceding constructor fields.
theorem recursive_template (Γ : Ctx n) (extra : Tel n a) (prior : Tel n j)
    (args : Tel (n+j) r) (later : Tel ((n+a)+j) b) (g : Globals ((n+j)+r))
    (raw : Raw) (read : decode g raw = some t)
    (typed : HasType u (args.context (prior.context Γ)) t A)
    (cutFits : r+j < 2^32) (extraFits : a < 2^32) (laterFits : b < 2^32) :
    let first := underN (underN (bump n a) j) r
    let second := underN (bump ((n+a)+j) b) r
    decode (moveGlobals second (moveGlobals first g))
      (shift (shift raw (word (r+j)) (word a)) (word r) (word b)) =
        some (ren (twoRen n a j r b) t) ∧
    HasType u (target Γ extra prior args later) (ren (twoRen n a j r b) t) (ren (twoRen n a j r b) A) := by
  have rFits : r < 2^32 := by omega
  dsimp only
  simp only [word,Nat.mod_eq_of_lt cutFits,Nat.mod_eq_of_lt extraFits,Nat.mod_eq_of_lt laterFits,
    Nat.mod_eq_of_lt rFits]
  constructor
  · have h1 := decode_shift _ _ _ _ _ (index_first n a j r) read
    have h2 := decode_shift _ _ _ _ _ (index_insert ((n+a)+j) b r) h1
    simpa only [ren_ren,twoRen] using h2
  · exact two_typed Γ extra prior args later typed

#print axioms decode_shift
#print axioms field_domain_sorted
#print axioms generated_field
#print axioms recursive_template
end Omega.IotaFormation.Minor
