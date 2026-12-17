import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos137.Beal
open Real

private theorem midEntropyTerm (x : ℝ) (hx : 0 < x) (n : ℕ) :
    -(x * log x) ≤ x * (n * log 2 - 1) + 1 / 2 ^ n := by
  have h := mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (show 0 < x * 2 ^ n by positivity)) hx.le
  rw [log_mul hx.ne' (by positivity), log_pow, mul_sub, mul_inv,
    ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx.ne', one_mul] at h
  rw [one_div]
  linarith

private theorem midEntropy (q : ℝ) (hq : 0 < q) (hu : q ≤ 1 / 24) :
    2 * (-(1 - q) * (eulerMascheroniConstant + log (2 * π)) -
      q * log q - (1 - q) * log (1 - q)) ≤ -3.8 := by
  have hg : 2.2 ≤ eulerMascheroniConstant + log (2 * π) := by
    have h := log_le_log (show (0 : ℝ) < 2 ^ 2 * (3 / 2) by norm_num)
      (show (2 : ℝ) ^ 2 * (3 / 2) ≤ 2 * π by linarith [pi_gt_three])
    rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at h
    have h' := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at h'
    linarith [one_half_lt_eulerMascheroniConstant, log_two_gt_d9]
  have hq' : 0 < 1 - q := by linarith
  have hc := mul_le_mul_of_nonneg_left hg hq'.le
  have hsmall := midEntropyTerm q hq 4
  have hlarge := midEntropyTerm (1-q) hq' 0
  norm_num at hsmall hlarge
  have hlog := mul_le_mul_of_nonneg_left log_two_lt_d9.le hq.le
  linarith only [hc, hu, hsmall, hlarge, hlog]

/-- Retain the loss from rounding √m to d in the comparison. -/
theorem midCost (H m d q : ℝ) (hm : 0 < m) (hd : 0 < d) (hq : 0 < q)
    (hu : q ≤ 1 / 24) (he : q = 1 / (4 * d)) :
    (1 - q) * (2 * H - log (m / 4) - 2 * log q) +
      2 * (-(1 - q) * (eulerMascheroniConstant + log (2 * π)) -
        q * log q - (1 - q) * log (1 - q)) ≤
      (1 - q) * (2 * H + 4.16 + (d^2 / m - 1)) - 3.8 := by
  have hprod : (m / 4) * (q * q) = ((2 : ℝ) ^ 6 * (d^2 / m))⁻¹ := by
    rw [he]
    field_simp
    ring
  have hid := congrArg log hprod
  rw [log_mul (by positivity) (by positivity), log_mul hq.ne' hq.ne',
      log_inv, log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at hid
  have h : 2 * H - log (m / 4) - 2 * log q ≤ 2 * H + 4.16 + (d^2 / m - 1) := by
    linarith only [hid, log_two_lt_d9, log_le_sub_one_of_pos (show 0 < d^2 / m by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by linarith)) (midEntropy q hq hu)

/-- Uniform upper bound for the coefficient of a discarded logarithm. -/
theorem midCap (m d q : ℝ) (hm : 0 < m) (hd : 0 < d) (_hq : 0 < q)
    (_hu : q ≤ 1 / 24) (he : q = 1 / (4 * d)) :
    2 + log (9 / (256 * q^2 * (m / 4))) ≤ 2.82 + (d^2 / m - 1) := by
  -- Keep the common band hypotheses in the public interface.
  have hprod : 9 / (256 * q^2 * (m / 4)) = 2 * (9 / 8) * (d^2 / m) := by
    rw [he]
    field_simp
    ring
  rw [hprod, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lt_d9, log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num),
    log_le_sub_one_of_pos (show 0 < d^2 / m by positivity)]

end Erdos137.Beal
