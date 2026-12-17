import PriceWarmPF
import UpMeasured
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  {I : Type} [Fintype I] {t : ℝ} (V : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))

def oldRate (old : Parts X Z → ℝ) :=
  ∑ i, ∑ l, (portion l)⁻¹ * ((packet hζ 1 t ((D i).V l)).R * old l /
    (Fintype.card Gal(E/ℚ):ℝ))

theorem past_split (T : Finset (FinPlace E)) (ht : costSet E M 1 t ⊆ T)
    (old : Parts X Z → ℝ) :
    past hζ t V fee D old = (∑ v ∈ T, v.place.weight * priorRate hζ v V fee D) +
      oldRate hζ V fee D old := by
  rw [prior_total hζ V fee D T ht]
  simp only [past,oldRate,mul_add,sum_add_distrib,div_eq_inv_mul]

set_option maxHeartbeats 1400000 in
theorem paid_total (s : ℕ) [NeZero s] (T : Finset (FinPlace E))
    (ht : costSet E M 1 t ⊆ T) (hs : ∀ v : FinPlace E, v ∉ T → v.abv s = 1)
    (old : Parts X Z → ℝ) (value det pg cg loss : FinPlace E → ℝ)
    (rate₀ det₀ ε η : ℝ) (hv : rate₀ ≤ ∑ v ∈ T, v.place.weight * value v)
    (hd : det₀ = ∑ v ∈ T, v.place.weight * det v)
    (hp : ∀ v ∈ T, priorRate hζ v V fee D +
      (∑ i, (packet hζ 1 t (V i)).R) * (multAt s v * log v.resPrime.val)
        + (value v - det v - ε) - η - pg v - cg v ≤ loss v) :
    (past hζ t V fee D old - oldRate hζ V fee D old) +
      log s * (∑ i, (packet hζ 1 t (V i)).R) + rate₀ - det₀ -
      (∑ v ∈ T, v.place.weight) * (ε+η) -
      (∑ v ∈ T, v.place.weight * pg v) - (∑ v ∈ T, v.place.weight * cg v)
    ≤ ∑ v ∈ T, v.place.weight * loss v := by
  have h₁ := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hp v hv) v.place.weight_pos.le
  let r := ∑ i, (packet hζ 1 t (V i)).R
  have h₂ (v : FinPlace E) :
      v.place.weight * (r * (multAt s v * log v.resPrime.val)) =
      v.place.weight * (multAt s v * log v.resPrime.val) * r := by ring
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h₁
  simp only [← sum_mul] at h₁
  have h₃ : (∑ v ∈ T, v.place.weight * (r * (multAt s v * log v.resPrime.val))) = log s * r := by
    simp_rw [h₂]
    rw [← sum_mul,mult_sum s T hs]
  rw [past_split hζ V fee D T ht]
  unfold r at h₃
  linarith only [h₁,h₃,hv,hd]

end
end Erdos137.Price
#print axioms Erdos137.Price.paid_total
