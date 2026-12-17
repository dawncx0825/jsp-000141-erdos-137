import Erdos137.LogMass

namespace Erdos137.Beal
open Real Finset

/-- Replace every term by the left endpoint. The total loss in logarithms
is at most one when the last term exceeds the square of the length. -/
theorem logBlockLoss (a m : ℕ) (ha : 1 ≤ a) (hX : (m+1)^2 < a+m) :
    ((m+1 : ℕ) : ℝ) * log (a+m : ℕ) - 1 ≤ log (block a (m+1)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hx' : (0 : ℝ) < (a+m : ℕ) := by exact_mod_cast (show 0 < a+m by omega)
  have hgap : (m+1)*m ≤ a := by nlinarith
  have hgap' : ((m+1 : ℕ) : ℝ) * ((m : ℝ) / a) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ ha', one_mul]
    exact_mod_cast hgap
  have ht := log_le_sub_one_of_pos (div_pos hx' ha')
  rw [log_div hx'.ne' ha'.ne', Nat.cast_add, add_div, div_self ha'.ne'] at ht
  have hdiff : log (a+m : ℕ) - log a ≤ (m : ℝ) / a := by
    rw [Nat.cast_add]
    linarith
  have hm := (mul_le_mul_of_nonneg_left hdiff
    (Nat.cast_nonneg (α := ℝ) (m+1))).trans hgap'
  have hprod : a^(m+1) ≤ block a (m+1) := by
    unfold block
    rw [show a^(m+1) = ∏ _i ∈ range (m+1), a by simp]
    exact Finset.prod_le_prod (fun i _ => Nat.le_add_right a i)
  have hb := log_le_log (pow_pos ha' (m+1))
    (show (a : ℝ)^(m+1) ≤ block a (m+1) by exact_mod_cast hprod)
  rw [log_pow] at hb
  linarith

end Erdos137.Beal
