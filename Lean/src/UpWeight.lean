import UpOuterEval

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory Real Filter Topology
open scoped Classical
noncomputable section

def weight (b : Bool) (u v : ℝ) := -u * Scalar.Sink.kernel b u v / (2*v)

theorem weight_deriv (b : Bool) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    HasDerivAt (fun t => -Kd b t u) (weight b u v) v := by
  have hp := hu.trans hv
  have hl := Real.hasDerivAt_log hp.ne'
  cases b
  · have ht := ((hasDerivAt_id' v).add_const u).log (by positivity : v+u ≠ 0)
    convert ((hl.sub ht).div_const 2).neg using 1
    · rfl
    simp only [weight,Scalar.Sink.kernel,Bool.false_eq_true,ite_false]
    field_simp
    ring
  have hn := sub_pos.mpr hv
  have ht := ((hasDerivAt_id' v).sub_const u).log hn.ne'
  have he : (fun t => -Kd true t u) =ᶠ[𝓝 v] (fun t => -((log (t-u) - log t)/2)) := by
    filter_upwards [lt_mem_nhds hv] with t ht
    simp only [Kd,ite_true,Shift.near,ite_eq_right ht.not_gt]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert ((ht.sub hl).div_const 2).neg using 1
  simp only [weight,Scalar.Sink.kernel,ite_true,abs_of_pos hn]
  field_simp
  ring

theorem weight_int (b : Bool) {u B t : ℝ} (hu : 0 < u) (hb : u < B) (ht : B ≤ t) :
    IntervalIntegrable (fun v => weight b u v * v^2) volume B t := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ht]
  intro v hv
  have hp := hb.trans_le hv.1
  have h1 : v-u ≠ 0 := (sub_pos.mpr hp).ne'
  have h2 : v+u ≠ 0 := (add_pos (hu.trans hp) hu).ne'
  have h3 := (hu.trans hp).ne'
  apply ContinuousAt.continuousWithinAt
  cases b <;> simp only [weight,Scalar.Sink.kernel,ite_true,Bool.false_eq_true,ite_false]
    <;> fun_prop (disch := positivity)

theorem weight_integral (b : Bool) {u B t : ℝ} (hu : 0 < u) (hb : u < B) (ht : B ≤ t) :
    (∫ v in B..t, weight b u v * v^2/v^2) = Kd b B u - Kd b t u := by
  have he (v : ℝ) (hv : v ∈ Set.uIcc B t) :
      HasDerivAt (fun x => -Kd b x u) (weight b u v * v^2/v^2) v := by
    rw [Set.uIcc_of_le ht] at hv
    have hp := hb.trans_le hv.1
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (hu.trans hp).ne')]
    exact weight_deriv b hu hp
  have hp := hu.trans hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
    (wInt hp (hp.trans_le ht) (weight_int b hu hb ht))]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.weight_integral
