import Erdos137.LogBlock
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Erdos137.Beal
open Finset Real

/-- Pair the factorial with its reversal, avoiding division by two in ℕ. -/
private theorem pairedFactorial (m : ℕ) :
    m.factorial * m.factorial * 4^m ≤ ((m+1)^2)^m := by
  have hfac : m.factorial = ∏ i ∈ range m, (i+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.factorial_succ, prod_range_succ, ← ih, mul_comm]
  have hpair (x y : ℕ) : x*y*4 ≤ (x+y)^2 := by
    have h : (x:ℝ)*y*4 ≤ ((x:ℝ)+y)^2 := by nlinarith [sq_nonneg ((x:ℝ)-y)]
    exact_mod_cast h
  calc
    _ = (∏ i ∈ range m, (i+1)) * (∏ i ∈ range m, (m-1-i+1)) *
        (∏ _i ∈ range m, (4:ℕ)) := by
      rw [prod_range_reflect (fun i => i+1) m, ← hfac, prod_const, card_range]
    _ ≤ ∏ _i ∈ range m, (m+1)^2 := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply Finset.prod_le_prod
      intro i hi
      rw [mem_range] at hi
      exact (hpair (i+1) (m-1-i+1)).trans (by rw [show (i+1)+(m-1-i+1) = m+1 by omega])
    _ = _ := by rw [prod_const, card_range]

/-- Pairing saves log 2 per factorial term against the primorial cost. -/
theorem betterMass (a m : ℕ) (ha : 1 ≤ a) (hk : 128 ≤ m+1) (hx : (m+1)^2 < a+m) :
    ((m+1 : ℕ) : ℝ) * log (a+m : ℕ) - 1 -
      ((m+1 : ℕ) : ℝ) * (log (m+1 : ℕ) + 0.694) ≤
    log (block a (m+1)) - log m.factorial - log (primorial m) := by
  have hpos : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hf := log_le_log (show (0:ℝ) < ((m.factorial * m.factorial * 4^m : ℕ) : ℝ) by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    positivity) (Nat.cast_le.mpr (pairedFactorial m))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_pow, log_mul (by positivity) (by positivity), log_mul hpos.ne' hpos.ne',
    log_pow, log_pow, log_pow, Nat.cast_ofNat] at hf
  have hp := log_le_log (show (0 : ℝ) < primorial m by exact_mod_cast primorial_pos m)
    (Nat.cast_le.mpr (primorial_le_four_pow m))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hp
  have hfour : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
  rw [hfour] at hf hp
  have hm : (m:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hl : 0 ≤ log (m+1 : ℕ) := log_nonneg (by exact_mod_cast (show 1 ≤ m+1 by omega))
  have hf' := mul_le_mul_of_nonneg_right hm hl
  have hp' := mul_le_mul_of_nonneg_left
    (by linarith [log_two_lt_d9] : log 2 ≤ 0.694) (Nat.cast_nonneg (α := ℝ) m)
  linarith [logBlockLoss a m ha hx]

end Erdos137.Beal
