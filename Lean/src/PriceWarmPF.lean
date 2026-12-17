import PriceWarmGap
import ScalarFramePF
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame
variable {E : Type} [Field E] [NumberField E] (s : ℕ) [NeZero s] (v : FinPlace E)

def multAt := padicValNat v.resPrime.val s

omit [NeZero s] in
theorem mult_dvd : v.resPrime.val^(multAt s v) ∣ s :=
  pow_padicValNat_dvd

theorem mult_abs :
    (multAt s v:ℝ)*log v.resPrime.val = -log (v.abv s) := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h := (show PPlace E v.resPrime.val from ⟨v,rfl⟩).abv_ratCast (s : ℚ)
  rw [Rat.cast_natCast,Rat.cast_natCast,Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (NeZero.ne s)),Padic.valuation_natCast,zpow_neg,zpow_natCast] at h
  change v.abv s = ((v.resPrime.val:ℝ)^padicValNat v.resPrime.val s)⁻¹ at h
  rw [h,log_inv,neg_neg,log_pow]
  rfl

theorem mult_sum (T : Finset (FinPlace E)) (hs : ∀ v : FinPlace E, v ∉ T → v.abv s = 1) :
    (∑ v ∈ T, v.place.weight * ((multAt s v:ℝ) * log v.resPrime.val)) = log s := by
  simp_rw [mult_abs]
  rw [← archLog_nat (E:=E)]
  exact (archLog_finite (s:E) (Nat.cast_ne_zero.mpr (NeZero.ne s)) (1 : Gal(E/ℚ)) T hs).symm

end
end Erdos137.Price
#print axioms Erdos137.Price.mult_dvd
#print axioms Erdos137.Price.mult_sum
