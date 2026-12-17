import Erdos137.LogCert
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

namespace Erdos137.Beal
open Real

/-- Upper prices in thousandths for the prime range of the short blocks. -/
def price (p : ℕ) : ℕ :=
  if p == 2 then 694 else
  if p == 3 then 1099 else
  if p == 5 then 1610 else
  if p == 7 then 1946 else
  if p == 11 then 2398 else
  if p == 13 then 2565 else
  if p == 17 then 2834 else
  if p == 19 then 2945 else
  if p == 23 then 3136 else
  if p == 29 then 3368 else
  if p == 31 then 3434 else 0

/-- Check a price using a dyadic reduction and the rational remainder bound. -/
private theorem priceAt (p b c : ℕ) (hc : price p = c) (hp : 0 < p)
    (hl : 1 ≤ (p:ℚ)/2^b) (hu : (p:ℚ)/2^b ≤ 2)
    (hcost : logHi (((p:ℚ)/2^b-1)/((p:ℚ)/2^b+1)) +
      (b:ℚ) * (693148/1000000) ≤ (c:ℚ)/1000) :
    log (p:ℝ) ≤ (price p : ℝ)/1000 := by
  have h := (logCert ((p:ℚ)/2^b) hl hu).2
  have h' : ((logHi (((p:ℚ)/2^b-1)/((p:ℚ)/2^b+1)) +
      (b:ℚ) * (693148/1000000) : ℚ):ℝ) ≤ (((c:ℚ)/1000 : ℚ):ℝ) :=
    Rat.cast_le.mpr hcost
  push_cast at h h'
  rw [log_div (by positivity) (by positivity), log_pow] at h
  rw [hc]
  have hb := mul_le_mul_of_nonneg_left
    (by linarith [log_two_lt_d9] : log 2 ≤ 693148/1000000)
    (Nat.cast_nonneg (α := ℝ) b)
  linarith only [h, h', hb]

private theorem smallPrimeList (p : ℕ) (hp : p.Prime) (h : p ≤ 33) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
    p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
  have hl := hp.two_le
  interval_cases p <;> revert hp <;> decide

set_option maxHeartbeats 1200000 in
theorem priceBound (p : ℕ) (hp : p.Prime) (h : p ≤ 33) :
    log (p:ℝ) ≤ (price p : ℝ)/1000 := by
  rcases smallPrimeList p hp h with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · apply priceAt 2 1 694 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 3 1 1099 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 5 2 1610 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 7 2 1946 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 11 3 2398 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 13 3 2565 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 17 4 2834 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 19 4 2945 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 23 4 3136 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 29 4 3368 rfl <;> norm_num [logHi, logLo]
  · apply priceAt 31 4 3434 rfl <;> norm_num [logHi, logLo]

theorem scaleBound (m : ℕ) (h : 16 ≤ m) : (1.386:ℝ) ≤ log ((m:ℝ)/4) := by
  have hm : (16:ℝ) ≤ m := by exact_mod_cast h
  have hl := log_le_log (show (0 : ℝ) < 2^2 by norm_num)
    (show (2:ℝ)^2 ≤ (m:ℝ)/4 by linarith)
  rw [log_pow, Nat.cast_ofNat] at hl
  linarith [log_two_gt_d9]

end Erdos137.Beal
