import UpTollMean

namespace Erdos137.Up
open NumberField Finset Real Erdos137.Price
open scoped Classical BigOperators
noncomputable section
variable {J I L : Type} [Fintype J] [Nonempty J] [Fintype I] [Fintype L]

def imbalance (b ω₀ : ℝ) (ω F : J × I × L → ℝ) :=
  ∑ x, (ω x-ω₀)*b*F x

theorem normalize_payment {b ω₀ : ℝ} (hb : 0 < b) (hw : 0 < ω₀) (ω F : J × I × L → ℝ)
    (r : ℝ) :
    (r + ∑ x, ω x*b*F x) / (Fintype.card J*b*ω₀) =
      (𝔼 j, ∑ i, ∑ l, F (j,i,l)) + (r+imbalance b ω₀ ω F)/(Fintype.card J*b*ω₀) := by
  have ht : (∑ x, ω x*b*F x) = ω₀*b * (∑ x, F x) + imbalance b ω₀ ω F := by
    rw [imbalance,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht, Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hj : 0 < (Fintype.card J:ℝ) := by positivity
  field_simp
  <;> ring

theorem imbalance_le (b ω₀ : ℝ) (ω F : J × I × L → ℝ) (hb : 0 ≤ b)
    {d T : ℝ} (hd : 0 ≤ d) (hω : ∀ i, |ω i - ω₀| ≤ d) (hF : ∀ i, |F i| ≤ T) :
    imbalance b ω₀ ω F ≤ (Fintype.card J:ℝ) * Fintype.card I * Fintype.card L * (d*b*T) := by
  unfold imbalance
  calc
    _ ≤ ∑ _x : J × I × L, d*b*T := by
      refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hb]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hω i) hb) (hF i)
        (abs_nonneg _) (mul_nonneg hd hb)
    _ = _ := by simp [Fintype.card_prod,mul_assoc]

end
end Erdos137.Up
#print axioms Erdos137.Up.normalize_payment
#print axioms Erdos137.Up.imbalance_le
