import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

namespace Erdos137.Beal
open Real

/-- Apply the logarithmic tangent bound at a dyadic multiple of x. -/
private theorem entropyDyadic (x : ℝ) (hx : 0 < x) (n : ℕ) :
    -(x * log x) ≤ x * (n * log 2 - 1) + 1 / 2 ^ n := by
  have h := mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (show 0 < x * 2 ^ n by positivity)) hx.le
  rw [log_mul hx.ne' (by positivity), log_pow, mul_sub, mul_inv,
    ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx.ne', one_mul] at h
  rw [one_div]
  linarith

private theorem gammaLower22 : 2.2 ≤ eulerMascheroniConstant + log (2 * π) := by
  have h := log_le_log (show (0 : ℝ) < 2 ^ 2 * (3 / 2) by norm_num)
    (show (2 : ℝ) ^ 2 * (3 / 2) ≤ 2 * π by linarith [pi_gt_three])
  rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at h
  have h' := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  norm_num at h'
  linarith [one_half_lt_eulerMascheroniConstant, log_two_gt_d9]

private theorem entropyCost (q : ℝ) (hq : 0 < q) (h40 : q ≤ 1 / 40) :
    2 * (-(1 - q) * (eulerMascheroniConstant + log (2 * π)) -
      q * log q - (1 - q) * log (1 - q)) ≤ -4 := by
  have hq' : 0 < 1 - q := by linarith
  have hc := mul_le_mul_of_nonneg_left gammaLower22 hq'.le
  have hsmall := entropyDyadic q hq 5
  have hlarge := entropyDyadic (1-q) hq' 0
  norm_num at hsmall hlarge
  have hlog := mul_le_mul_of_nonneg_left log_two_lt_d9.le hq.le
  linarith only [hc, h40, hsmall, hlarge, hlog]

/-- Scalar upper bound valid already at q ≤ 1/40. -/
theorem betterCost (H m q : ℝ) (hH : 0 ≤ H) (hm : 0 < m) (hq : 0 < q)
    (h40 : q ≤ 1 / 40) (heq : q * q * m = 1 / 16) :
    (1 - q) * (2 * H - log (m / 4) - 2 * log q) +
      2 * (-(1 - q) * (eulerMascheroniConstant + log (2 * π)) -
        q * log q - (1 - q) * log (1 - q)) ≤ 2 * H + 4.2 - 4.0 := by
  have hq' : 0 < 1 - q := by linarith
  have hprod : (m / 4) * (q * q) = ((2 : ℝ) ^ 6)⁻¹ := by
    linarith only [heq]
  have hid := congrArg log hprod
  rw [log_mul (by positivity) (by positivity), log_mul hq.ne' hq.ne',
      log_inv, log_pow, Nat.cast_ofNat] at hid
  have hmain : (1 - q) * (2 * H - log (m / 4) - 2 * log q) ≤ 2 * H + 4.2 := by
    have h : 2 * H - log (m / 4) - 2 * log q ≤ 2 * H + 4.2 := by
      linarith only [hid, log_two_lt_d9]
    exact (mul_le_mul_of_nonneg_left h hq'.le).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  linarith only [hmain, entropyCost q hq h40]

/-- The narrower cutoff q = 1 / (6 √m) gives the logarithmic constant log 144. -/
theorem betterCost36 (H m q : ℝ) (hH : 0 ≤ H) (hm : 0 < m) (hq : 0 < q)
    (h40 : q ≤ 1 / 40) (heq : q * q * m = 1 / 36) :
    (1 - q) * (2 * H - log (m / 4) - 2 * log q) +
      2 * (-(1 - q) * (eulerMascheroniConstant + log (2 * π)) -
        q * log q - (1 - q) * log (1 - q)) ≤ 2 * H + 5 - 4 := by
  have hq' : 0 < 1 - q := by linarith
  have hprod : (m / 4) * (q * q) = ((2 : ℝ) ^ 7 * (9 / 8))⁻¹ := by
    linarith only [heq]
  have hid := congrArg log hprod
  rw [log_mul (by positivity) (by positivity), log_mul hq.ne' hq.ne',
      log_inv, log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at hid
  have hmain : (1 - q) * (2 * H - log (m / 4) - 2 * log q) ≤ 2 * H + 5 := by
    have h : 2 * H - log (m / 4) - 2 * log q ≤ 2 * H + 5 := by
      linarith only [hid, log_two_lt_d9, log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)]
    exact (mul_le_mul_of_nonneg_left h hq'.le).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  linarith only [hmain, entropyCost q hq h40]

end Erdos137.Beal
