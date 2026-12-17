import OAI.NumberTheory.Beal.PowerPrice.Penalty
import Mathlib.Tactic.LinearCombination

/- A logarithmic remainder suffices uniformly for all multi-indices.
   The scalar penalty is exactly the one in OpenAI PowerPrice.Penalty. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.PowerPrice Real Finset

theorem log_fact (k : ℕ) :
    log (k.factorial : ℝ) ≤ (k : ℝ) * log k - k + 1 + log k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    let m := k + 1
    have hm : 0 < (m : ℝ) := by unfold m; positivity
    have hh := log_le_sub_one_of_pos (show 0 < (m : ℝ) / (m + 1) by positivity)
    rw [log_div hm.ne' (by positivity)] at hh
    have h := (le_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mp (le_sub_iff_add_le.mp hh)
    change log ((m+1).factorial : ℝ) ≤ ((m+1 : ℕ):ℝ) * log ((m+1 : ℕ):ℝ)
      - ((m+1 : ℕ):ℝ) + 1 + log ((m+1 : ℕ):ℝ)
    have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) hf.ne', Nat.cast_add, Nat.cast_one]
    change log (m.factorial : ℝ) ≤ (m : ℝ) * log m - m + 1 + log m at ih
    linear_combination ih + h

def radius (C b : ℝ) (k : ℕ) := √b * exp (-C) * √k

theorem radius_nonneg (C b : ℝ) (k : ℕ) : 0 ≤ radius C b k := by
  unfold radius
  positivity

theorem radius_pow_pos (C : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    0 < radius C b k ^ k := by
  by_cases hz : k = 0
  · simp [hz]
  unfold radius
  positivity

theorem penalty (C : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    exp (-b * pen (exp (-2*C)) b k) * (k.factorial : ℝ) * exp (k / 2 : ℝ) ≤
      exp (1 + log k) * radius C b k ^ k := by
  by_cases hz : k = 0
  · simp [hz]
  have hk : 0 < (k : ℝ) := by positivity
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp : (k : ℝ) * (log k - log (b * exp (-2*C)) - 1) ≤ pen (exp (-2*C)) b k * (2*b) := by
    rw [pen, div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) hk.le
  rw [log_mul hb.ne' (by positivity), log_exp] at hp
  unfold radius
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) hf.ne', log_exp, log_exp, log_mul (by positivity) (by positivity),
    log_exp, log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_sqrt hb.le, log_sqrt hk.le]
  linear_combination log_fact k + hp / 2
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.penalty
