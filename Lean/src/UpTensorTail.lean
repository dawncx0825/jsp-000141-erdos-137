import UpTensorMoment
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

def outside (b z : ℝ) := if b ≤ |z| then (1:ℝ) else 0

theorem outside_le (b z : ℝ) :
    outside b z ≤ exp (-b) * (exp z + exp (-z)) := by
  unfold outside
  split
  next h =>
    have hz : exp |z| ≤ exp z + exp (-z) := by
      rcases le_total 0 z with hl|hl
      · rw [abs_of_nonneg hl]; exact le_add_of_nonneg_right (exp_pos _).le
      rw [abs_of_nonpos hl]; exact le_add_of_nonneg_left (exp_pos _).le
    exact (show 1 = exp (-b) * exp b by rw [← exp_add,neg_add_cancel,exp_zero]).trans_le
      (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h).trans hz) (exp_pos _).le)
  positivity

theorem exponential_tail (x : I → A → ℝ) (hz : ∀ i, (𝔼 j, x i j) = 0)
    {u : ℝ} (h : ∀ i j, |x i j| ≤ u) (hu : u ≤ 1) (b : ℝ) :
    (𝔼 y : I → A, outside b (∑ i, x i (y i))) ≤
      2 * exp (Fintype.card I*u^2-b) := by
  have h₁ := product_moment x hz h hu
  have h₂ := product_moment (fun i j => - x i j)
    (by simp [expect_neg_distrib,hz]) (u:=u) (fun i j => by simpa using h i j) hu
  simp only [sum_neg_distrib] at h₂
  refine le_trans (expect_le_expect (fun y _ => outside_le b (∑ i, x i (y i)))) ?_
  rw [← mul_expect,expect_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le).trans_eq
  rw [sub_eq_add_neg,exp_add]; ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.exponential_tail
