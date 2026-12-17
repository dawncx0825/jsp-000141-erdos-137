import GeomHermitePenalty
import GeomHermiteCauchy

/- Factorial and penalty losses, with an explicit logarithmic total. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.Gauss Real Finset
variable {ν : Type} [Fintype ν]

def loss (d : ν →₀ ℕ) := ∑ i, (1 + log (d i))

def charge (C b : ℝ) (d : ν →₀ ℕ) := ∑ i, pen (exp (-2*C)) b (d i)

theorem loss_nonneg (d : ν →₀ ℕ) : 0 ≤ loss d := by
  refine sum_nonneg fun i _ => ?_
  by_cases h : d i = 0
  · simp [h]
  exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

theorem loss_le (d : ν →₀ ℕ) {N : ℝ} (hN : 1 ≤ N) (h : ∀ i, (d i : ℝ) ≤ N) :
    loss d ≤ Fintype.card ν * (1 + log N) := by
  rw [← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => add_le_add le_rfl ?_
  by_cases hi : d i = 0
  · simpa [hi] using log_nonneg hN
  exact log_le_log (by positivity) (h i)

theorem product_bound (C : ℝ) {b : ℝ} (hb : 0 < b) (d : ν →₀ ℕ) {Q V : ℝ}
    (hv : 0 ≤ V) (h : mon d (fun i => radius C b (d i)) * V ≤
      exp ((b*Q + ∑ i, (d i : ℝ))/2)) :
    exp (-b * charge C b d) * ((∏ i, (d i).factorial : ℕ) * V) ≤
      exp (b*Q/2 + loss d) := by
  have hpos : 0 < mon d (fun i => radius C b (d i)) := by
    exact prod_pos (fun i _ => radius_pow_pos C hb (d i))
  have he := prod_le_prod₀ (s := univ) (f := fun i => exp (-b * pen (exp (-2*C)) b (d i))
      * ((d i).factorial : ℝ) * exp ((d i : ℝ)/2))
      (fun i _ => by positivity) (fun i _ => penalty C hb (d i))
  simp only [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← sum_div, ← Nat.cast_prod] at he
  have em : mon d (fun i => radius C b (d i)) = ∏ i, radius C b (d i) ^ d i :=
    d.prod_fintype _ (fun _ => pow_zero _)
  rw [← em] at he
  apply le_of_mul_le_mul_right _ (mul_pos hpos (exp_pos ((∑ i, (d i : ℝ))/2)))
  have hf := mul_le_mul he h (by positivity) (by positivity)
  rw [add_div, exp_add] at hf
  rw [charge, loss, exp_add]
  convert hf using 1 <;> ring

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.product_bound
