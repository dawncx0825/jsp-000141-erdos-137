import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

namespace Erdos137.Shift
open Real
noncomputable section

theorem summable_log_sq : Summable (fun k : ℕ => log k / (k:ℝ)^2) := by
  have h := (Real.summable_one_div_nat_rpow.mpr
    (show (1:ℝ) < 3/2 by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (Real.log_natCast_nonneg _)
    (sq_nonneg _)) (fun k => ?_) h
  by_cases hk : k = 0
  · simp [hk]
  have hp : 0 < (k:ℝ) := by positivity
  have hl := log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/2)
  refine (div_le_div_of_nonneg_right hl (sq_nonneg _)).trans_eq ?_
  have he : (k:ℝ)^2 = (k:ℝ)^(1/2:ℝ) * (k:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add hp,show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  rw [he]
  field_simp

theorem summable_log_coeff : Summable (fun k : ℕ => log k / (2*π^2*k^2)) := by
  refine (summable_log_sq.div_const (2*π^2)).congr fun k => ?_
  change log k / (k:ℝ)^2 / (2*π^2) = _
  rw [div_div,mul_comm ((k:ℝ)^2)]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.summable_log_coeff
