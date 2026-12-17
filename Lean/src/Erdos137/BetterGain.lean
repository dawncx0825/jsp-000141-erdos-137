import Erdos137.LongGain

namespace Erdos137.Beal
open Real

theorem betterParam (m : ℝ) (hm : 127 ≤ m) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/40 ∧ q*q*m = 1/36 := by
  have hp : 0 < m := by linarith
  have hr : 11 < √m := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    linarith
  refine ⟨1/(6*√m),by positivity,?_,?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith
  · field_simp
    nlinarith [Real.sq_sqrt hp.le]

theorem betterGain (m i q : ℝ) (hm : 0 < m) (hi : 0 ≤ i) (hi' : i ≤ m)
    (hq : 0 < q) (hu : q ≤ 1/40) (he : q*q*m = 1/36) :
    2*q ≤ gain q (2*q) - 2*q*(log (normSq m i)/2) := by
  have hn : 0 < normSq m i := by unfold normSq; positivity
  have hx : normSq m i ≤ (3/(16*q))^2 := by
    have hb : normSq m i ≤ 5*m/4 := by
      unfold normSq
      field_simp
      nlinarith [mul_nonneg hi (sub_nonneg.mpr hi')]
    apply hb.trans
    field_simp
    nlinarith
  have hl := log_le_log hn hx
  rw [log_pow, Nat.cast_ofNat] at hl
  rw [gainTwice q hq (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hl hq.le]

end Erdos137.Beal
