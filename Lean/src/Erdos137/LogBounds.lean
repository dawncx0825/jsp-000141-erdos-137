import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos137
open Real

private theorem tangent (y : ℝ) (hy : 0 < y) (n : ℕ) :
    log y ≤ n * log 2 + y/2^n - 1 := by
  have h := log_le_sub_one_of_pos (show 0 < y/2^n by positivity)
  rw [log_div hy.ne' (by positivity), log_pow] at h
  linarith

theorem smallPrimesCost (X : ℕ) (hX : 262144 ≤ X) :
    ((X.sqrt : ℝ)+1)*log X ≤ (X : ℝ)*log 2/27 := by
  have hx : (262144 : ℝ) ≤ X := by exact_mod_cast hX
  let y := √(X : ℝ)
  have hy : 512 ≤ y := by
    change 512 ≤ √(X : ℝ)
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have ey : y^2 = X := sq_sqrt (by positivity)
  have hlog : log (X : ℝ) = 2*log y := by
    conv_lhs => rw [← ey, log_pow, Nat.cast_ofNat]
  have hup : log (X : ℝ) ≤ 13*y/512 := by
    rw [hlog]
    linarith [tangent y (by linarith) 9, log_two_lt_d9]
  have ht : (X.sqrt : ℝ)+1 ≤ (513/512)*y := by
    have h : (X.sqrt : ℝ) ≤ y := Real.nat_sqrt_le_real_sqrt
    linarith
  calc
    _ ≤ (513/512*y)*(13*y/512) :=
      mul_le_mul ht hup (log_nonneg (by linarith)) (by linarith)
    _ ≤ (X : ℝ)*log 2/27 := by
      nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) X)]

theorem largeRatioCost (X k : ℕ) (hX : 262144 ≤ X) (hk : X ≤ k^2) :
    ((k.sqrt : ℝ)+1)*log X ≤ (k : ℝ)*log 2 := by
  have hk' : 512 ≤ k := by nlinarith
  have hkr : (512 : ℝ) ≤ k := by exact_mod_cast hk'
  let y := √(k : ℝ)
  have hy : 22 ≤ y := by
    change 22 ≤ √(k : ℝ)
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have ey : y^2 = k := sq_sqrt (by positivity)
  have hxl : (262144 : ℝ) ≤ X := by exact_mod_cast hX
  have h : (X : ℝ) ≤ y^4 := by
    rw [show y^4 = (y^2)^2 by ring, ey]
    exact_mod_cast hk
  have hup : log (X : ℝ) ≤ 3*y/5 := by
    apply (log_le_log (by linarith) h).trans
    rw [log_pow]
    norm_num
    linarith [tangent y (by linarith) 4, log_two_lt_d9]
  have ht : (k.sqrt : ℝ)+1 ≤ 23/22*y := by
    have h' : (k.sqrt : ℝ) ≤ y := Real.nat_sqrt_le_real_sqrt
    linarith
  calc
    _ ≤ (23/22*y)*(3*y/5) :=
      mul_le_mul ht hup (log_nonneg (by linarith)) (by linarith)
    _ ≤ (k : ℝ)*log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]

end Erdos137
