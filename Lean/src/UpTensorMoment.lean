import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

/-- Tensor concentration for C5. No probability-space or measurability hypotheses. -/
theorem average_product (f : I → A → ℝ) :
    (𝔼 x : I → A, ∏ i, f i (x i)) = ∏ i, (𝔼 j, f i j) := by
  simp only [expect_eq_sum_div_card,prod_div_distrib,card_univ,Fintype.card_fun,
    prod_const,Nat.cast_pow,Fintype.prod_sum]

theorem single_moment (x : A → ℝ) (hz : (𝔼 j, x j) = 0)
    {u : ℝ} (h : ∀ j, |x j| ≤ u) (hu : u ≤ 1) :
    (𝔼 j, exp (x j)) ≤ exp (u^2) := by
  calc
    _ ≤ 𝔼 j, (x j + (u^2+1)) := by
      refine expect_le_expect fun j _ => ?_
      have he := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le ((h j).trans hu))
      have hm := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      rw [sq_abs] at hm
      linarith
    _ ≤ _ := by rw [expect_add_distrib,hz,zero_add,expect_const univ_nonempty]; exact add_one_le_exp _

theorem product_moment (x : I → A → ℝ) (hz : ∀ i, (𝔼 j, x i j) = 0)
    {u : ℝ} (h : ∀ i j, |x i j| ≤ u) (hu : u ≤ 1) :
    (𝔼 y : I → A, exp (∑ i, x i (y i))) ≤ exp (Fintype.card I * u^2) := by
  simp_rw [exp_sum]
  rw [average_product (fun i j => exp (x i j)),exp_nat_mul]
  exact (prod_le_prod₀ (fun i _ => expect_nonneg fun j _ => (exp_pos _).le)
    (fun i _ => single_moment _ (hz i) (h i) hu)).trans_eq (by rw [prod_const,card_univ])

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.average_product
#print axioms Erdos137.Calibration.product_moment
