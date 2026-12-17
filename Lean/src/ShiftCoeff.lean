import ShiftSine
import Mathlib.Analysis.Fourier.AddCircle

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
noncomputable section

def V (x : ℝ) := ∫ t in (0:ℝ)..x, signal t

@[simp] lemma V_zero : V 0 = 0 := by simp [V]
@[simp] lemma V_one : V 1 = 0 := signal_mean

lemma V_cont : ContinuousOn V (uIcc 0 1) :=
  intervalIntegral.continuousOn_primitive_interval' signal_int left_mem_uIcc

lemma V_deriv (x : ℝ) (hx : x ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) :
    HasDerivAt V (signal x) x := by
  simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at hx
  apply intervalIntegral.integral_hasDerivAt_right _ _ (signal_cont hx)
  · apply signal_int.mono_set
    rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2.le
  · exact ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hx,
      (show ContinuousOn signal (Ioo 0 1) from fun _ h =>
        (signal_cont h).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo⟩

lemma V_cos {k : ℕ} (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, V x * cos (freq k*x)) = log k / freq k ^ 2 := by
  have hp : 0 < freq k := by unfold freq; positivity
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (v:=fun x => sin (freq k*x)) (v':=fun x => cos (freq k*x)*freq k)
    V_cont (by fun_prop) V_deriv
    (fun x _ => by simpa using ((hasDerivAt_id' x).const_mul (freq k)).sin)
    signal_int ((show Continuous (fun x => cos (freq k*x)*freq k) by fun_prop).intervalIntegrable _ _)
  simp only [← mul_assoc, intervalIntegral.integral_mul_const, V_one,V_zero,zero_mul,sub_zero,
    zero_sub] at h
  rw [eq_div_iff (by positivity),sq,← mul_assoc,h]
  linarith [coeff_sin hk]

lemma V_sin {k : ℕ} (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, V x * sin (freq k*x)) = 0 := by
  have hp : 0 < freq k := by unfold freq; positivity
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (v:=fun x => cos (freq k*x)) (v':=fun x => sin (freq k*x)*(-freq k))
    V_cont (by fun_prop) V_deriv
    (fun x _ => by simpa using ((hasDerivAt_id' x).const_mul (freq k)).cos)
    signal_int ((show Continuous (fun x => sin (freq k*x)*(-freq k)) by fun_prop).intervalIntegrable _ _)
  simp only [← mul_assoc, intervalIntegral.integral_mul_const, V_one,V_zero,zero_mul,sub_zero,
    signal_cos (a:=freq k) (Real.cos_nat_mul_two_pi k) (freq_sin k)] at h
  exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr hp.ne')

end
end Erdos137.Shift
