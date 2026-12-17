import Erdos137.MidNat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos137.Beal
open Finset Real

/-- The sum of truncated differences in the denominator represents
the absolute difference. Its square removes the sign. -/
theorem denCast (m i : ℕ) :
    (denTerm m i : ℝ) = 4*((m:ℝ)^2+4*((m:ℝ)-2*i)^2) := by
  unfold denTerm
  rcases le_total (2*i) m with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    push_cast [Nat.cast_sub h]
    rfl
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    push_cast [Nat.cast_sub h]
    ring

/-- Convert a single integer product comparison to a lower bound for
the sum of logarithms of the individual ratios. -/
theorem midProduct (m d e : ℕ) (hm : 0 < m) (hd : 0 < d)
    (h : 2^e * (∏ i ∈ range (m+1), denTerm m i) ≤ (9*m*d^2)^(m+1)) :
    (e:ℝ)*0.693 ≤ ∑ i ∈ range (m+1), log ((9*(m:ℝ)*d^2)/(denTerm m i:ℝ)) := by
  have hden (i : ℕ) : 0 < (denTerm m i : ℝ) := by
    rw [denCast]
    positivity
  have hn : 0 < 9*(m:ℝ)*d^2 := by positivity
  have hp : 0 < ∏ i ∈ range (m+1), (denTerm m i : ℝ) :=
    prod_pos (fun i _ => hden i)
  have ht : (2:ℝ)^e * (∏ i ∈ range (m+1), (denTerm m i : ℝ)) ≤
      (9*(m:ℝ)*d^2)^(m+1) := by exact_mod_cast h
  have hl := log_le_log (mul_pos (pow_pos (by norm_num) e) hp) ht
  rw [log_mul (by positivity) hp.ne', log_pow, log_prod (fun i _ => (hden i).ne'),
    log_pow] at hl
  have hsum : (∑ i ∈ range (m+1), log ((9*(m:ℝ)*d^2)/(denTerm m i:ℝ))) =
      ∑ i ∈ range (m+1), (log (9*(m:ℝ)*d^2) - log (denTerm m i : ℝ)) :=
    sum_congr rfl (fun i _ => log_div hn.ne' (hden i).ne')
  rw [hsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have he := mul_le_mul_of_nonneg_left
    (by linarith [log_two_gt_d9] : 0.693 ≤ log 2) (Nat.cast_nonneg (α := ℝ) e)
  linarith only [hl, he]

end Erdos137.Beal
