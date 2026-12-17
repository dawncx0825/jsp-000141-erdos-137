import Erdos137.SmallCost

namespace Erdos137.Beal
open Real

/-- Fixed reciprocal cutoff 2/25. The coefficients of both logarithms
of the interval widths are negative, so only lower bounds are needed. -/
theorem smallRHS (H m : ℝ) (hm : 0 < m) :
    (1-(2/25:ℝ))*(2*H-log (m/4)-2*log (2/25:ℝ)) +
      2*(-(1-(2/25:ℝ))*(eulerMascheroniConstant+log (2*π)) -
        (2/25:ℝ)*log (2/25:ℝ) - (1-(2/25:ℝ))*log (1-(2/25:ℝ))) ≤
    1.84*H - 0.92*log (m/4) + 0.762 := by
  have hq := (logCert (32/25) (by norm_num) (by norm_num)).1
  have hr := (logCert (46/25) (by norm_num) (by norm_num)).1
  norm_num [logLo] at hq hr
  have eq : log (32/25) = 4 * log 2 + log (2/25) := by
    rw [show (32:ℝ)/25 = 2^4 * (2/25) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  have er : log (46/25) = log 2 + log (1-2/25) := by
    rw [show (46:ℝ)/25 = 2 * (1-2/25) by norm_num, log_mul (by norm_num) (by norm_num)]
  rw [log_div hm.ne' (by norm_num)]
  linarith only [hq, hr, eq, er, smallGamma, log_two_lt_d9]

end Erdos137.Beal
