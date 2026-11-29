import ArenaGrants

namespace Omega.Strengthening.CacheScope

private theorem upR_comp (r : Ren m n) (q : Ren n p) :
    (upR q ∘ upR r) = upR (q ∘ r) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem ren_ren (t : Tm m) (r : Ren m n) (q : Ren n p) :
    ren q (ren r t) = ren (q ∘ r) t := by
  induction t generalizing n p with
  | var | const | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [ren, ia, ib, upR_comp]

private theorem upS_pre (r : Ren m n) (s : Sub n p) : upS s ∘ upR r = upS (s ∘ r) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem sub_ren (t : Tm m) (r : Ren m n) (s : Sub n p) :
    sub s (ren r t) = sub (s ∘ r) t := by
  induction t generalizing n p with
  | var | const | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [ren, sub, ia, ib, upS_pre]

private theorem upS_post (s : Sub m n) (r : Ren n p) :
    ren (upR r) ∘ upS s = upS (ren r ∘ s) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change ren (upR r) (ren Fin.succ (s j)) = ren Fin.succ (ren r (s j))
  simp only [ren_ren]
  rfl

theorem ren_sub (t : Tm m) (s : Sub m n) (r : Ren n p) :
    ren r (sub s t) = sub (ren r ∘ s) t := by
  induction t generalizing n p with
  | var | const | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [ren, sub, ia, ib, upS_post]

theorem ren_plug (t : Tm (m+1)) (a : Tm m) (r : Ren m n) :
    ren r (plug a t) = plug (ren r a) (ren (upR r) t) := by
  simp only [plug, ren_sub, sub_ren]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem ren_closed (r : Ren m n) (t : Tm 0) : ren r (weaken t) = weaken t := by
  simp only [weaken, ren_ren]
  congr 1
  exact funext (fun i => i.elim0)

private def Injective (r : Ren m n) := ∀ ⦃i j⦄, r i = r j → i = j

private theorem lift_injective (hr : Injective r) : Injective (upR r) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    exact Fin.cases (fun _ => rfl) (fun j h => (Fin.succ_ne_zero (r j) h.symm).elim) j
  · intro j
    exact Fin.cases (fun h => (Fin.succ_ne_zero (r i) h).elim)
      (fun j h => congrArg Fin.succ (hr (Fin.succ_inj.mp h))) j

private theorem ren_injective (a : Tm m) (b : Tm m) (r : Ren m n) (hr : Injective r)
    (eq : ren r a = ren r b) : a = b := by
  induction a generalizing n with
  | var i => cases b <;> simp_all [ren, Injective] <;> exact hr eq
  | const i | univ i => cases b <;> simp_all [ren]
  | pi _ _ ih jh | lam _ _ ih jh | app _ _ ih jh =>
    cases b <;> simp_all [ren] <;>
      first | contradiction | exact ⟨ih _ _ hr eq.1,jh _ _ (lift_injective hr) eq.2⟩
            | exact ⟨ih _ _ hr eq.1,jh _ _ hr eq.2⟩

private theorem step_forward {a b : Tm m} (step : Step s a b) (r : Ren m n) :
    Step s (ren r (a : Tm m)) (ren r b) := by
  induction step generalizing n with
  | beta => rw [ren_plug]; exact .beta
  | delta h d => rw [ren_closed]; exact .delta h d
  | piL _ ih | piR _ ih | lamL _ ih | lamR _ ih | appL _ ih | appR _ ih =>
    first | exact .piL (ih _) | exact .piR (ih _) | exact .lamL (ih _)
          | exact .lamR (ih _) | exact .appL (ih _) | exact .appR (ih _)

private theorem step_back (a : Tm m) (r : Ren m n) (step : Step s (ren r a) b) :
    ∃ a', Step s a a' ∧ b = ren r a' := by
  induction a generalizing n with
  | var i | univ i => cases step
  | const i =>
    cases step with
    | delta h d => exact ⟨_,.delta h d,(ren_closed _ _).symm⟩
  | pi A B ih jh | lam A B ih jh =>
    cases step <;> rename_i h <;>
      first
      | obtain ⟨_,st,rfl⟩ := ih _ h; exact ⟨_,.piL st,rfl⟩
      | obtain ⟨_,st,rfl⟩ := ih _ h; exact ⟨_,.lamL st,rfl⟩
      | obtain ⟨_,st,rfl⟩ := jh _ h; exact ⟨_,.piR st,rfl⟩
      | obtain ⟨_,st,rfl⟩ := jh _ h; exact ⟨_,.lamR st,rfl⟩
  | app f a ih jh =>
    change Step s (.app (ren r f) (ren r a)) b at step
    generalize he : ren r f = head at step
    cases step with
    | beta =>
      cases f <;> simp only [ren, reduceCtorEq, Tm.lam.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨_,.beta,(ren_plug ..).symm⟩
    | appL h =>
      obtain ⟨_,st,rfl⟩ := ih r (he ▸ h)
      exact ⟨_,.appL st,rfl⟩
    | appR h =>
      obtain ⟨_,st,rfl⟩ := jh r h
      exact ⟨_,.appR st,by simp [ren,he]⟩

private theorem steps_forward {a b : Tm m} (steps : Steps s a b) (r : Ren m n) :
    Steps s (ren r a) (ren r b) := by
  induction steps with
  | refl => exact .refl
  | cons st _ ih => exact .cons (step_forward st r) ih

private theorem steps_back_aux {x y : Tm n} (steps : Steps s x y) :
    ∀ {m} (r : Ren m n) (a : Tm m), (x : Tm n) = ren r a →
      ∃ b, Steps s a b ∧ y = ren r b := by
  induction steps with
  | refl => exact fun _ a eq => ⟨a,.refl,eq⟩
  | cons st _ ih =>
    intro m r a eq
    obtain ⟨b,st',hb⟩ := step_back a r (eq ▸ st)
    obtain ⟨c,tail,hc⟩ := ih r b hb
    exact ⟨c,.cons st' tail,hc⟩

private theorem conv_back (r : Ren m n) (hr : Injective r) (a b : Tm m)
    (conv : Conv s (ren r a) (ren r b)) : Conv s a b := by
  obtain ⟨_,l,h⟩ := conv
  obtain ⟨u,lu,eq⟩ := steps_back_aux l r a rfl
  obtain ⟨v,rv,eq'⟩ := steps_back_aux h r b rfl
  exact ⟨u,lu,ren_injective u v r hr (eq.symm.trans eq') ▸ rv⟩

private def Preserves (r : Ren m n) (Γ : Ctx m) (Δ : Ctx n) :=
  ∀ i, Δ.get (r i) = ren r (Γ.get i)

private theorem under_binder (ok : Preserves r Γ Δ) (A) :
    Preserves (upR r) (.ext Γ A) (.ext Δ (ren r A)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ren Fin.succ (ren r A) = ren (upR r) (ren Fin.succ A)
    simp only [ren_ren]
    rfl
  · change ren Fin.succ (Δ.get (r j)) = ren (upR r) (ren Fin.succ (Γ.get j))
    rw [ok]; simp only [ren_ren]; rfl

private theorem synth_forward {Γ : Ctx m} (typing : Synth s Γ a A) (r : Ren m n)
    (Δ : Ctx n) (ok : Preserves r Γ Δ) : Synth s Δ (ren r a) (ren r A) := by
  induction typing generalizing n with
  | var i => rw [← ok]; exact .var _
  | const h => rw [ren_closed]; exact .const h
  | sort => exact .sort
  | pi _ rx _ ry ia ib => exact .pi (ia _ _ ok) (steps_forward rx _) (ib _ _ (under_binder ok _)) (steps_forward ry _)
  | lam _ rx _ ia ib => exact .lam (ia _ _ ok) (steps_forward rx _) (ib _ _ (under_binder ok _))
  | app _ rf _ conv ifn ia =>
    obtain ⟨_,l,h⟩ := conv
    rw [ren_plug]
    exact .app (ifn _ _ ok) (steps_forward rf _) (ia _ _ ok) ⟨_,steps_forward l _,steps_forward h _⟩

private theorem sort_back (r : Ren m n) (a : Tm m) (steps : Steps s (ren r a) (.univ i)) :
    Steps s a (.univ i) := by
  obtain ⟨b,h,eq⟩ := steps_back_aux steps r a rfl
  cases b <;> simp_all [ren]

private theorem pi_back (r : Ren m n) (a : Tm m) (steps : Steps s (ren r a) (.pi A B)) :
    ∃ D E, Steps s a (.pi D E) ∧ A = ren r D ∧ B = ren (upR r) E := by
  obtain ⟨b,h,eq⟩ := steps_back_aux steps r a rfl
  cases b <;> simp_all [ren]
  exact ⟨_,_,h,rfl,rfl⟩

private theorem synth_back (a : Tm m) (r : Ren m n) (hr : Injective r)
    (Γ : Ctx m) (Δ : Ctx n) (ok : Preserves r Γ Δ) (typing : Synth s Δ (ren r a) A) :
    ∃ C, Synth s Γ a C ∧ A = ren r C := by
  induction a generalizing n with
  | var i => cases typing; exact ⟨_,.var i,ok i⟩
  | const i => cases typing with | const hit => exact ⟨_,.const hit,(ren_closed _ _).symm⟩
  | univ i => cases typing; exact ⟨_,.sort,rfl⟩
  | pi A B ih jh =>
    cases typing with
    | pi tx rx ty ry =>
      obtain ⟨_,ta,rfl⟩ := ih r hr Γ Δ ok tx
      obtain ⟨_,tb,rfl⟩ := jh _ (lift_injective hr) _ _ (under_binder ok A) ty
      exact ⟨_,.pi ta (sort_back _ _ rx) tb (sort_back _ _ ry),rfl⟩
  | lam A b ih jh =>
    cases typing with
    | lam tx rx ty =>
      obtain ⟨_,ta,rfl⟩ := ih r hr Γ Δ ok tx
      obtain ⟨_,tb,rfl⟩ := jh _ (lift_injective hr) _ _ (under_binder ok A) ty
      exact ⟨_,.lam ta (sort_back _ _ rx) tb,rfl⟩
  | app f a ih jh =>
    cases typing with
    | app tf rf ta conv =>
      obtain ⟨_,tf',rfl⟩ := ih r hr Γ Δ ok tf
      obtain ⟨_,_,red,rfl,rfl⟩ := pi_back r _ rf
      obtain ⟨_,ta',rfl⟩ := jh r hr Γ Δ ok ta
      exact ⟨_,.app tf' red ta' (conv_back r hr _ _ conv),(ren_plug ..).symm⟩

-- Synthesis computes this exact type. An arbitrary type convertible to the
-- synthesized type can mention additional locals.
theorem closed_result (Γ : Ctx n) (a : Tm 0) (typing : Synth s Γ (weaken a) A) :
    ∃ C, Synth s .empty a C ∧ A = weaken C :=
  synth_back a Fin.elim0 (fun {i} => i.elim0) .empty Γ (fun i => i.elim0) typing

open ArenaGrants
variable {H : Type} {get : H → TermRow H} {bound : H → Option Nat}

private def SameIndices (r : Ren m n) := ∀ i, (r i).val = i.val

private theorem under_same (same : SameIndices r) : SameIndices (upR r) :=
  Fin.cases rfl (fun j => congrArg Nat.succ (same j))

private theorem stored_ren (a : Tm m) (r : Ren m n) (same : SameIndices r) (h : H) :
    Stored get h (ren r a) ↔ Stored get h a := by
  induction a generalizing n h with
  | var i =>
    constructor
    · intro p; cases p with | var _ row => exact .var _ ((same i) ▸ row)
    · intro p; cases p with | var _ row => exact .var _ ((same i).symm ▸ row)
  | const i | univ i =>
    constructor <;> intro p <;> cases p <;> first | exact .const ‹_› | exact .sort ‹_›
  | pi _ _ ih jh | lam _ _ ih jh | app _ _ ih jh =>
    constructor <;> intro p <;> cases p <;> rename_i row left right <;> first
      | exact .pi row ((ih _ same _).mp left) ((jh _ (under_same same) _).mp right)
      | exact .lam row ((ih _ same _).mp left) ((jh _ (under_same same) _).mp right)
      | exact .app row ((ih _ same _).mp left) ((jh _ same _).mp right)
      | exact .pi row ((ih _ same _).mpr left) ((jh _ (under_same same) _).mpr right)
      | exact .lam row ((ih _ same _).mpr left) ((jh _ (under_same same) _).mpr right)
      | exact .app row ((ih _ same _).mpr left) ((jh _ same _).mpr right)

theorem stored_closed_weaken {t : Tm 0} (h : Stored get k t) : Stored get k (weaken t : Tm n) :=
  (stored_ren t Fin.elim0 (fun i => i.elim0) k).mpr h

-- Variables use checked addition. A child under a binder can require one
-- more local than its parent. A missing child summary propagates.
private def pairBound (domain body : Option Nat) (binders : Nat) : Option Nat := do
  return max (← domain) ((← body) - binders)

def rowBound (bound : H → Option Nat) (limit : Nat) : TermRow H → Option Nat
  | .variable i => if i < limit then some (i+1) else none
  | .sort _ | .constant _ => some 0
  | .pi a b | .lambda a b => pairBound (bound a) (bound b) 1
  | .apply a b => pairBound (bound a) (bound b) 0

-- The implication permits missing or unavailable summaries. Only a successful
-- lookup is evidence about the row authenticated by that handle.
def Recorded (get : H → TermRow H) (bound : H → Option Nat) (limit : Nat) :=
  ∀ h b, bound h = some b → rowBound bound limit (get h) = some b

private theorem pair_room (left right : Option Nat) (binders needed depth : Nat)
    (eq : pairBound left right binders = some needed) (room : needed ≤ depth) :
    ∃ l r, left = some l ∧ right = some r ∧ l ≤ depth ∧ r ≤ depth + binders := by
  cases left <;> cases right <;> simp_all [pairBound]
  omega

private theorem recover_term (p : Stored get h (a : Tm n)) (summary : Recorded get bound limit)
    (hit : bound h = some needed) (room : needed ≤ d) (r : Ren d n) (same : SameIndices r) :
    ∃ u, a = ren r u := by
  induction p generalizing d needed with
  | var i row =>
    have eq := summary _ _ hit
    rw [row] at eq
    simp only [rowBound] at eq
    split at eq
    · cases eq
      let j : Fin d := ⟨i.val,room⟩
      exact ⟨.var j,congrArg Tm.var (Fin.ext (same j).symm)⟩
    · contradiction
  | sort row => rename_i l; exact ⟨.univ l,rfl⟩
  | const row => rename_i i; exact ⟨.const i,rfl⟩
  | pi row _ _ ih jh | lam row _ _ ih jh | app row _ _ ih jh =>
    have eq := summary _ _ hit
    rw [row] at eq
    obtain ⟨_,_,hl,hr,ld,rd⟩ := pair_room _ _ _ _ _ eq room
    obtain ⟨u,rfl⟩ := ih hl ld r same
    first
    | obtain ⟨v,rfl⟩ := jh hr rd (upR r) (under_same same)
      first | exact ⟨.pi u v,rfl⟩ | exact ⟨.lam u v,rfl⟩
    | obtain ⟨v,rfl⟩ := jh hr rd r same
      exact ⟨.app u v,rfl⟩

-- A cached type obtained in any context can be read from the same physical
-- handle and used under any other local binders in the same signature.
theorem reuse_closed_handles (summary : Recorded get bound limit) (closed : bound h = some 0)
    (input : Stored get h a) (output : Stored get k A) (typing : Synth s Γ a A) (Δ : Ctx n) :
    ∃ (t T : Tm 0), Stored get h t ∧ Stored get k T ∧ Synth s .empty t T ∧
      Stored get h (weaken t : Tm n) ∧ Stored get k (weaken T : Tm n) ∧
      Synth s Δ (weaken t) (weaken T) := by
  obtain ⟨t,rfl⟩ := recover_term input summary closed (Nat.le_refl 0) Fin.elim0 (fun i => i.elim0)
  obtain ⟨T,der,rfl⟩ := closed_result Γ t typing
  have phys (v : Tm 0) (key : _) (depth : Nat) :
      Stored get key (weaken v : Tm depth) ↔ Stored get key v :=
    stored_ren v Fin.elim0 (fun i => i.elim0) key
  have src := (phys t h _).mp input
  have ty := (phys T k _).mp output
  exact ⟨t,T,src,ty,der,(phys t h n).mpr src,(phys T k n).mpr ty,
    synth_forward der Fin.elim0 Δ (fun i => i.elim0)⟩

-- Checking against a convertible type really can introduce a free local.
-- The witness is closed; the supplied type discards its free argument by beta.
theorem checking_can_return_open_type (s : Sig) (Γ : Ctx 1) :
    ∃ t : Tm 1, Checks s Γ (.univ 0) t ∧ ¬ ∃ T : Tm 0, t = weaken T := by
  refine ⟨.app (.lam (.univ 0) (.univ 1)) (.var 0), ⟨_,.sort,_,.refl,.cons .beta .refl⟩,?_⟩
  rintro ⟨T,eq⟩
  cases T <;> simp_all [weaken, ren]
  rename_i arg
  cases arg <;> simp_all [ren]
  exact Fin.elim0 ‹Fin 0›

#print axioms checking_can_return_open_type
#print axioms closed_result
#print axioms reuse_closed_handles
end Omega.Strengthening.CacheScope
