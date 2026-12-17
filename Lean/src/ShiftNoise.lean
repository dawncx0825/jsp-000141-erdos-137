import ShiftDensity

namespace Erdos137.Shift
open Real Set MeasureTheory Filter Topology
noncomputable section

namespace Slot
variable (s : Slot) {A B a X K : ℝ} (J : JumpTest)

lemma noise_dom (hb : 0 < B) (ha : B < A) (hl : 0 < a)
    (hj : ∀ u, 0 < u → |J.eval u| ≤ K) (X : ℝ) :
    ∀ᵐ u : ℝ, u ∈ Ioc a X →
      ‖J.eval u * s.noise A B X u / u^2‖ ≤
        K * envelope 4 (s.premium+1) (s.bErr A B) X u := by
  filter_upwards [s.noise_ae hb ha X] with u h hu
  have hp := hl.trans hu.1
  have he := h hp hu.2
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (pow_pos hp 2)]
  apply (div_le_div_of_nonneg_right (mul_le_mul (hj u hp) he
    (abs_nonneg _) ((abs_nonneg _).trans (hj u hp))) (sq_nonneg u)).trans_eq
  unfold envelope
  field_simp

theorem noise_limit (hb : 0 < B) (ha : B < A) (hl : 0 < a)
    (hj : ∀ u, 0 < u → |J.eval u| ≤ K) :
    Tendsto (fun X => ∫ u in a..X, J.eval u * s.noise A B X u / u^2) atTop (𝓝 0) := by
  have h := (envelope_limit 4 (s.premium+1) _ hl (s.bErr_lim hb ha)).const_mul K
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop a] with X hx
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le hx (s.noise_dom J hb ha hl hj X)
    ((envelope_int _ _ _ hl hx).const_mul _)

end Slot

namespace JumpTest
variable (J : JumpTest) {a X : ℝ}

lemma int_weighted (ha : 0 < a) (hx : a ≤ X) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a X) :
    IntervalIntegrable (fun u => J.eval u * g u / u^2) volume a X := by
  have hi : IntervalIntegrable (fun t => ∑ i ∈ J.trunc X, J.slice i g t) volume a X :=
    intervalIntegrable_iff.mpr (integrable_finsetSum _ fun i _ => (J.slice_int i ha hx hg).def')
  refine hi.congr_uIoo ?_
  rw [uIoo_of_le hx]
  exact fun t ht => (J.expand ht.2.le g).symm

end JumpTest
end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.noise_limit
