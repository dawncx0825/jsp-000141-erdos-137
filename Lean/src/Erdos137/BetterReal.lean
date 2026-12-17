import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos137.Beal
open Real

theorem scaledLog (k u : ℝ) (hk : 128 ≤ k) (hu : 0 < u) (he : k ≤ 36*u^2) :
    1.88 ≤ u ∧ log k ≤ 4.86 + 1.1*(u-1.88) := by
  have hl : 1.88 ≤ u := by nlinarith
  have ht : k ≤ 2^7*(u/1.88)^2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg u]
  have h := log_le_log (by linarith) ht
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at h
  have ht' := log_le_sub_one_of_pos (show 0 < u/1.88 by positivity)
  norm_num at h ht'
  exact ⟨hl,by linarith [log_two_lt_d9, ht']⟩

theorem scaledGain {H u L : ℝ} (hH : 12.47 ≤ H) (hL : 2*L ≤ H)
    (hl : 1.88 ≤ u) (hu : L ≤ 4.86+1.1*(u-1.88)) :
    H+0.525 < u*(H-L-0.694) := by
  by_cases h : 2.4 ≤ u
  · have he : 0 ≤ H-L-0.694 := by linarith
    linarith [mul_le_mul_of_nonneg_right h he]
  have he : 0 ≤ H-L-0.694-1.88*1.1 := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr hl) he]

theorem betterReal {k H q A : ℝ} (hk : 128 ≤ k) (hH : 12.47 ≤ H)
    (hL : 2 * log k ≤ H) (hq : 0 < q) (hu : q ≤ 1/40)
    (he : q*q*(k-1) = 1/36)
    (hA : k * H - 1 - k * (log k + 0.694) ≤ A) :
    2*(1-q) < 2*q*(A-2*H) ∧ 2*H+5-4 < (2*q)*A := by
  have hp : 0 < k := by linarith
  have he' : k ≤ 36*(k*q)^2 := by
    nlinarith [congrArg (fun t : ℝ => t*k) he, mul_nonneg hp.le (sq_nonneg q)]
  obtain ⟨h1,h2⟩ := scaledLog k (k*q) hk (by positivity) he'
  have h := scaledGain hH hL h1 h2
  have ht := mul_le_mul_of_nonneg_left hA hq.le
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ H)]
  · linarith

end Erdos137.Beal
