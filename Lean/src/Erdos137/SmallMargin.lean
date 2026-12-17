import Erdos137.LogBlock
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos137.Beal
open Real

/-- A uniform positive margin after subtracting the two endpoint charges. -/
theorem smallMargin (a m : ℕ) (ha : 2^18 < a) (hl : 16 ≤ m) (hu : m ≤ 33)
    (hx : (m+1)^2 < a+m) :
    (1.84:ℝ) < 0.07*(log (block a (m+1)) - log m.factorial - log (primorial m)) -
      2*(0.18*log (a+m : ℕ)) := by
  have hH : 12.47 ≤ log (a+m : ℕ) := by
    have h := log_le_log (show (0:ℝ) < 2^18 by norm_num)
      (show (2:ℝ)^18 ≤ (a+m : ℕ) by exact_mod_cast (show 2^18 ≤ a+m by omega))
    rw [log_pow, Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  have hfac : m.factorial ≤ (2^6)^m :=
    (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) _)
  have hf := log_le_log (show (0:ℝ) < m.factorial by exact_mod_cast Nat.factorial_pos m)
    (Nat.cast_le.mpr hfac)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow, Nat.cast_ofNat] at hf
  have hp := log_le_log (show (0:ℝ) < primorial m by exact_mod_cast primorial_pos m)
    (Nat.cast_le.mpr (primorial_le_four_pow m))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow,
    Nat.cast_ofNat] at hp
  have hc := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.7 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) m)
  have hs := mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ m by exact_mod_cast hl)
    (show 0 ≤ log (a+m : ℕ) - 5.6 by linarith)
  have hb := logBlockLoss a m (by omega) hx
  rw [Nat.cast_add_one] at hb
  linarith only [hb, hH, hf, hp, hc, hs]

end Erdos137.Beal
