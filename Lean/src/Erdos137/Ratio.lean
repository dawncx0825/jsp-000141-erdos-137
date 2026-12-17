import Erdos137.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos137
open Real

theorem ratioBound (X k t d : ℕ) (hx : 6 ≤ X) (hk : 2*k ≤ X) (hk' : 4 ≤ k)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ X.choose k → p ≤ k)
    (cut : ∀ p : ℕ, t < p → X < p^(d+1)) :
    (k : ℝ)*log ((X : ℝ)/(2*k)) + 2*k*log 2 <
    ((t : ℝ)+1)*log X + 2*(min k (X/3) : ℕ)*d*log 2 := by
  have h1 := chooseUpper X k t d hx hk smooth cut
  have h2 := chooseScale X k hk
  have h3 := Nat.four_pow_lt_mul_centralBinom k hk'
  have h4 : X^k * 4^k < k * ((2*k)^k * (X^t * 4^(min k (X/3)*d))) := by
    calc
      _ < X^k * (k * k.centralBinom) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = k * (X^k * k.centralBinom) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h1))
  have h5 : (X : ℝ)^k * 4^k <
      (k : ℝ) * ((2*(k : ℝ))^k * ((X : ℝ)^t * 4^(min k (X/3)*d))) := by exact_mod_cast h4
  have xp : 0 < (X : ℝ) := by positivity
  have kp : 0 < (k : ℝ) := by positivity
  have h6 := log_lt_log (by positivity) h5
  simp only [log_mul (by positivity : (X : ℝ)^k ≠ 0) (by positivity : (4 : ℝ)^k ≠ 0)] at h6
  rw [log_mul kp.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow,
    Nat.cast_mul, show log 4 = 2 * log 2 by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num] at h6
  rw [log_div xp.ne' (by positivity)]
  have h7 := log_le_log kp (show (k : ℝ) ≤ X by exact_mod_cast (by omega : k ≤ X))
  linarith

theorem dyadic (X k : ℝ) (hk : 0 < k) (n : ℕ) (h : 2^(n+1)*k ≤ X) :
    n * (k*log 2) ≤ k*log (X/(2*k)) := by
  have h' : (2:ℝ)^n ≤ X/(2*k) := by
    rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ]
    exact h
  have hh := log_le_log (by positivity) h'
  rw [log_pow] at hh
  exact (by linarith [mul_le_mul_of_nonneg_left hh hk.le])

theorem ratioCost (X k m : ℝ) (hk : 0 < k) (hx : 2*k ≤ X) (hu : X ≤ 128*k)
    (hm : m ≤ k) (hm' : 3*m ≤ X) :
    X*log 2/27 + 2*m*log 2 ≤ k*log (X/(2*k)) + 2*k*log 2 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hl : 0 ≤ k*log (X/(2*k)) := mul_nonneg hk.le
    (log_nonneg ((one_le_div (by positivity)).mpr hx))
  have hk2 := mul_pos hk hp
  have hm2 := mul_le_mul_of_nonneg_right hm hp.le
  by_cases h : 2*X ≤ 5*k
  · linarith [mul_le_mul_of_nonneg_right hm' hp.le, mul_le_mul_of_nonneg_right h hp.le]
  by_cases h4 : X ≤ 4*k
  · have ha : 5/4 ≤ X/(2*k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hb := log_le_sub_one_of_pos (show 0 < ((5:ℝ)/4)⁻¹ by norm_num)
    rw [log_inv] at hb
    have hc : log 2 / 4 ≤ log (X/(2*k)) := by
      linarith [log_le_log (by norm_num) ha, log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left hc hk.le, mul_le_mul_of_nonneg_right h4 hp.le]
  by_cases h16 : X ≤ 16*k
  · linarith [dyadic X k hk 1 (by norm_num; linarith), mul_le_mul_of_nonneg_right h16 hp.le]
  by_cases h64 : X ≤ 64*k
  · linarith [dyadic X k hk 3 (by norm_num; linarith), mul_le_mul_of_nonneg_right h64 hp.le]
  linarith [dyadic X k hk 5 (by norm_num; linarith), mul_le_mul_of_nonneg_right hu hp.le]

end Erdos137
