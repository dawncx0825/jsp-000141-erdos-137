import Erdos137.SmallCost

namespace Erdos137.Beal
open Real

/-- Scalar term at radius 5/2 and reciprocal cutoff 3/32. -/
theorem radiusRHS (H : ℝ) :
    (1-(3/32:ℝ))*(2*H-log (5/2)-2*log (3/32:ℝ)) +
      2*(-(1-(3/32:ℝ))*(eulerMascheroniConstant+log (2*π)) -
        (3/32:ℝ)*log (3/32:ℝ) - (1-(3/32:ℝ))*log (1-(3/32:ℝ))) ≤
    (1.8125:ℝ)*H - 0.293 := by
  have hq := (logCert (3/2) (by norm_num) (by norm_num)).1
  have hr := (logCert (29/16) (by norm_num) (by norm_num)).1
  have hs := (logCert (5/4) (by norm_num) (by norm_num)).1
  norm_num [logLo] at hq hr hs
  have eq : log (3/2) = 4 * log 2 + log (3/32) := by
    rw [show (3:ℝ)/2 = 2^4 * (3/32) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  have er : log (29/16) = log 2 + log (1-3/32) := by
    rw [show (29:ℝ)/16 = 2 * (1-3/32) by norm_num, log_mul (by norm_num) (by norm_num)]
  have es : log (5/2) = log 2 + log (5/4) := by
    rw [show (5:ℝ)/2 = 2 * (5/4) by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [hq, hr, hs, eq, er, es, smallGamma, log_two_lt_d9]

end Erdos137.Beal
