import ShiftDerivative

namespace Erdos137.Shift
open Real Set MeasureTheory
noncomputable section

variable {p a b : ℝ}

lemma near_int (p a b : ℝ) : IntervalIntegrable (near p) volume a b := by
  have h1 : IntervalIntegrable (fun u => log (u-p)) volume a b := by
    simpa using (show IntervalIntegrable log volume (a-p) (b-p) by simp).comp_sub_right p
  have h2 : IntervalIntegrable (fun u => log (p-u)) volume a b := by
    simpa using (show IntervalIntegrable log volume (p-a) (p-b) by simp).comp_sub_left p
  have hu : IntervalIntegrable (fun u => (log p - log (u-p))/2 - Trace.gammaZero) volume a b :=
    ((intervalIntegrable_const.sub h1).div_const _).sub intervalIntegrable_const
  have hv : IntervalIntegrable (fun u => (log (p-u)-log p)/2) volume a b :=
    (h2.sub intervalIntegrable_const).div_const _
  rw [intervalIntegrable_iff]
  exact Integrable.piecewise (s:=Ioi p) measurableSet_Ioi hu.def'.integrableOn hv.def'.integrableOn

lemma far_int (p a b : ℝ) : IntervalIntegrable (far p) volume a b := by
  have hh : IntervalIntegrable (fun t => log (p+t)) volume a b := by
    simpa using (show IntervalIntegrable log volume (p+a) (p+b) by simp).comp_add_left p
  exact (intervalIntegrable_const.sub hh).div_const _

lemma wInt {f : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (hi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun u => f u/u^2) volume a b := by
  simp_rw [div_eq_mul_inv]
  exact hi.mul_continuousOn ((continuousOn_id.pow 2).inv₀ fun _ h =>
    pow_ne_zero _ ((lt_min ha hb).trans_le h.1).ne')

lemma same_cont (x : ℝ) : Continuous (sameEnd x) := by
  have h : Continuous Trace.logPart := Real.continuous_mul_log
  unfold sameEnd sameEnd.entropyK
  fun_prop

lemma opp_cont (x : ℝ) : Continuous (oppEnd x) := by
  have h : Continuous Trace.logPart := Real.continuous_mul_log
  unfold oppEnd
  fun_prop

lemma near_value_piece (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) (he : p ∉ Ioo a b) :
    (∫ u in a..b, near p u/u^2) = sameEnd p⁻¹ a⁻¹ - sameEnd p⁻¹ b⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => -sameEnd p⁻¹ t⁻¹) (Icc a b) :=
    ((same_cont _).comp_continuousOn (continuousOn_id.inv₀
      (fun _ h => (ha.trans_le h.1).ne'))).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun _ h => near_deriv hp (ha.trans h.1) (ne_of_mem_of_not_mem h he).symm)
    (wInt ha (ha.trans_le hab) (near_int p a b))]
  ring

theorem near_value (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, near p u/u^2) = sameEnd p⁻¹ a⁻¹ - sameEnd p⁻¹ b⁻¹ := by
  by_cases he : p ∈ Ioo a b
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (wInt ha hp (near_int p a p)) (wInt hp (ha.trans_le hab) (near_int p p b)),
      near_value_piece hp ha he.1.le (by simp),near_value_piece hp hp he.2.le (by simp)]
    ring
  exact near_value_piece hp ha hab he

theorem far_value (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, far p u/u^2) = oppEnd p⁻¹ a⁻¹ - oppEnd p⁻¹ b⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => -oppEnd p⁻¹ t⁻¹) (Icc a b) :=
    ((opp_cont _).comp_continuousOn (continuousOn_id.inv₀
      (fun _ h => (ha.trans_le h.1).ne'))).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun _ h => far_deriv hp (ha.trans h.1)) (wInt ha (ha.trans_le hab) (far_int p a b))]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.near_value
#print axioms Erdos137.Shift.far_value
