import MeanBound

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
local notation "γ" => Real.eulerMascheroniConstant

def expense (y : ℝ) := ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d / d * (log y - log d)

theorem expense_harm {y : ℝ} (hy : 1 ≤ y) :
    |logSum ⌊y⌋₊ - (expense y + γ*mangoldtSum y)| ≤ 14 := by
  have hp : 0 < y := by linarith
  rw [harm_conv,expense,mangoldtSum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ d ∈ Ioc 0 ⌊y⌋₊, 2/y*Λ d)
  · refine sum_le_sum fun d hd => ?_
    have hn : (0:ℝ) < d := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
    have hl : (d:ℝ) ≤ y := (Nat.cast_le.mpr (mem_Ioc.mp hd).2).trans (Nat.floor_le hp.le)
    have he := harm_floor ((one_le_div hn).mpr hl)
    rw [log_div hp.ne' hn.ne'] at he
    have ht : 0 ≤ Λ d/d := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hn.le
    rw [show Λ d/d * harm ⌊y/d⌋₊ - (Λ d/d * (log y - log d) + γ*(Λ d/d)) =
      (Λ d/d) * (harm ⌊y/d⌋₊ - γ - (log y - log d)) by ring, abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left he ht).trans_eq (by field_simp)
  · rw [← mul_sum,← Chebyshev.psi]
    apply (mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hp.le)
      (show 0 ≤ 2/y by positivity)).trans
    rw [mul_left_comm,div_mul_cancel₀ _ hp.ne']
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem expense_bound {y : ℝ} (hy : 1 ≤ y) :
    |(log y)^2/2 - expense y - γ*log y| ≤ 32 := by
  have h₁ := abs_le.mp (expense_harm hy)
  have h₂ := abs_le.mp (logSum_floor hy)
  have h₃ := mul_le_mul_of_nonneg_left (mangoldt_bound hy) gamma_bounds.1.le
  rw [← abs_of_pos gamma_bounds.1,← abs_mul,abs_le] at h₃
  rw [abs_le]
  constructor <;> linarith [abs_of_pos gamma_bounds.1,gamma_bounds.2]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.expense_bound
