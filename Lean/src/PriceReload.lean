import PriceLift
import PriceDescent

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical
noncomputable section

variable {K : Type} [Field K] (n m : ℕ)

def insertZero : ModO K m →+ ModO K (n*m) :=
  (modO m).toAddMonoidHom.liftOfSurjective modO_surjective
    ⟨(mulBy (n : 𝓞 K) ()).comp (modO (n*m)).toAddMonoidHom,by
      intro x hx
      obtain ⟨y,rfl⟩ := modO_eq_zero.mp hx
      rw [AddMonoidHom.mem_ker]
      change modO (n*m) (n : 𝓞 K) * modO (n*m) ((m : 𝓞 K) * y) = 0
      rw [← map_mul,modO_eq_zero,Nat.cast_mul,← mul_assoc]
      exact dvd_mul_right ..⟩

theorem insertZero_modO (x : 𝓞 K) :
    insertZero n m (modO m x) = modO (n*m) ((n:𝓞 K)*x) := by
  rw [map_mul]
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertZero_inj [NumberField K] [NeZero n] : Function.Injective (insertZero (K:=K) n m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [insertZero_modO,modO_eq_zero,Nat.cast_mul] at hx
  rw [modO_eq_zero]
  exact (mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne n : (n:𝓞 K) ≠ 0)).mp hx

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {β : Type} [Finite β]

def shiftIn (_i : ι) : (β → ModO K m) →+ (β → ModO K (n*m)) :=
  AddMonoidHom.pi fun k => (insertZero n m).comp (Pi.evalAddMonoidHom _ k)

omit [Finite β] in
theorem shiftIn_inj [NumberField K] [NeZero n] (i : ι) :
    Function.Injective (shiftIn (β:=β) (K:=K) n m i) :=
  fun _ _ h => funext fun k => insertZero_inj n m (congrFun h k)

omit [Finite β] in
theorem shiftIn_zero (i : ι) (x : β → ModO K m) :
    FlagOverlap.lower (dvd_mul_right n m) i (shiftIn n m i x) = 0 := by
  funext k
  change down (dvd_mul_right n m) i (insertZero n m (x k)) = 0
  obtain ⟨y,hy⟩ := modO_surjective (x k)
  rw [← hy,insertZero_modO,down_modO,modO_eq_zero]
  exact dvd_mul_right ..

variable [NumberField K] [NeZero n] [NeZero m] {H : ℝ}

theorem reload (q : BProbe L I (fun _ => β → ModO K m)) (hH : 0 ≤ H) (hq : q.Ceil H) :
    let F := (tap H : BProbe L I (fun _ => β → ModO K n)).pull
      (FlagOverlap.lower (dvd_mul_right n m))
    ∃ Q : BProbe L I (fun _ => β → ModO K (n*m)), F ≤ Q ∧ Q.Ceil H ∧
      Q.pull (shiftIn n m) = q ∧ Q.cap = F.cap + q.cap ∧
      ∀ A : BProbe L I (fun _ => β → ModO K (n*m)), A.Ceil H →
        q ≤ A.pull (shiftIn n m) → Q ≤ F ⊔ A := by
  intro F
  have hs (i : ι) : Function.Surjective
      (FlagOverlap.lower (K:=K) (α:=β) (dvd_mul_right n m) i) := by
    intro x
    choose y hy using fun k => surj_reduce (dvd_mul_right n m) (x k)
    exact ⟨y,funext hy⟩
  have hc : Nat.card (β → ModO K (n*m)) = Nat.card (β → ModO K m)*Nat.card (β → ModO K n) := by
    simp only [Nat.card_fun,ModO.card,mul_pow,mul_comm]
  obtain ⟨Q,h₁,h₂,h₃,h₄,h₅⟩ := prefix_lift (shiftIn n m) q (FlagOverlap.lower
    (dvd_mul_right n m)) hH (shiftIn_inj n m) hs (shiftIn_zero n m) hc hq
  refine ⟨Q,h₁,h₂,h₃,?_,h₅⟩
  unfold F
  rw [cap_pull _ _ (.of_forall hs),cap_tap hH,h₄]

end
end Erdos137.Price
#print axioms Erdos137.Price.reload
