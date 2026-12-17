import Erdos137.Geometry
import Mathlib.Analysis.Complex.ExponentialBounds

open Real
namespace Erdos137.Beal
noncomputable section

theorem longParam (m : ℝ) (hm : 511 ≤ m) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/80 ∧ q*q*m = 1/16 ∧ 11/2 < (m+1)*q := by
  have hp : 0 < m := by linarith
  have hr : 22 < √m := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 22)]
    linarith
  have he := Real.sq_sqrt hp.le
  refine ⟨1/(4*√m),by positivity,?_,?_,?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem gainTwice (q : ℝ) (hq : 0 < q) (hu : q ≤ 1/4) :
    gain q (2*q) = 2*q*(1+log (3/(16*q))) := by
  unfold gain
  rw [clipInterior hq (by norm_num) (by linarith) (by linarith),
    clipInterior hq (by norm_num) (by linarith) (by linarith)]
  have he : log ((1/2)/(2*q)) + log ((3/2)/(2*q)) + log q = log (3/(16*q)) := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) hq.ne']
    congr 1
    field_simp
    ring
  rw [← he]
  ring

theorem longGain (m i q : ℝ) (hm : 0 < m) (hi : 0 ≤ i) (hi' : i ≤ m)
    (hq : 0 < q) (hu : q ≤ 1/40) (he : q*q*m = 1/16) :
    1.18*q ≤ gain q (2*q) - 2*q*(log (normSq m i)/2) := by
  have hn : 0 < normSq m i := by unfold normSq; positivity
  have hb : normSq m i ≤ 5*m/4 := by
    unfold normSq
    field_simp
    nlinarith [mul_nonneg hi (sub_nonneg.mpr hi')]
  have hx : 9/20 * normSq m i ≤ (3/(16*q))^2 := by
    refine (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 9/20 by norm_num)).trans ?_
    field_simp
    nlinarith
  have hl := log_le_log (by positivity) hx
  rw [log_mul (by norm_num) hn.ne', log_pow, Nat.cast_ofNat] at hl
  have h0 : -(0.82:ℝ) ≤ log (9/20) := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 10/9 by norm_num)
    rw [show (9:ℝ)/20 = ((10/9)*2)⁻¹ by norm_num, log_inv,
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  rw [gainTwice q hq (by linarith)]
  have h1 : -(0.82:ℝ) + log (normSq m i) ≤ 2*log (3/(16*q)) := by linarith
  linarith [mul_le_mul_of_nonneg_left h1 hq.le]

end
end Erdos137.Beal
