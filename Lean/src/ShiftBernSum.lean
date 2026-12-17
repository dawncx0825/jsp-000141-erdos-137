import ShiftBernCos
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.PSeries

namespace Erdos137.Shift
open Real
open scoped ArithmeticFunction
noncomputable section

theorem summable_mangoldt_sq : Summable (fun n : ℕ => Λ n / (n:ℝ)^2) := by
  have h := (Real.summable_one_div_nat_rpow.mpr
    (show (1:ℝ) < 3/2 by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < (n:ℝ) := by positivity
  have hl := (ArithmeticFunction.vonMangoldt_le_log (n:=n)).trans
    (log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/2))
  refine (div_le_div_of_nonneg_right hl (sq_nonneg _)).trans_eq ?_
  have he : (n:ℝ)^2 = (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add hp,show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  rw [he]
  field_simp

theorem bernCos_bound (x : ℝ) (k : ℕ) : |bernCos x k| ≤ 1 / (k:ℝ)^2 := by
  rw [bernCos,abs_div,abs_of_nonneg (show 0 ≤ 2*π^2*k^2 by positivity),← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity),abs_le]
  constructor <;> nlinarith [Real.pi_gt_three,Real.neg_one_le_cos (k*(2*π)*x),
    Real.cos_le_one (k*(2*π)*x)]

def bernPair (x : ℝ) (p : ℕ × ℕ) :=
  Λ p.1 / (p.1:ℝ)^2 * bernCos (p.1*x) p.2

theorem summable_bernPair (x : ℝ) : Summable (bernPair x) := by
  have hs := summable_mangoldt_sq.mul_of_nonneg
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    (fun n => show 0 ≤ Λ n / (n:ℝ)^2 by positivity)
    (fun k => show (0:ℝ) ≤ 1 / k^2 by positivity)
  refine Summable.of_norm_bounded hs fun p => ?_
  rw [Real.norm_eq_abs,bernPair,abs_mul,abs_of_nonneg
    (show 0 ≤ Λ p.1 / (p.1:ℝ)^2 by positivity)]
  exact mul_le_mul_of_nonneg_left (bernCos_bound ..) (by positivity)

theorem sum_mangoldt_saw (x : ℝ) :
    HasSum (fun n : ℕ => Λ n / (n:ℝ)^2 * primitiveSaw (n*x)) (∑' p, bernPair x p) :=
  (summable_bernPair x).hasSum.prod_fiberwise fun n =>
    (bernCos_sum (n*x)).mul_left (Λ n / (n:ℝ)^2)

theorem summable_mangoldt_saw (x : ℝ) :
    Summable (fun n : ℕ => Λ n / (n:ℝ)^2 * primitiveSaw (n*x)) :=
  (sum_mangoldt_saw x).summable

end
end Erdos137.Shift
#print axioms Erdos137.Shift.summable_mangoldt_saw
