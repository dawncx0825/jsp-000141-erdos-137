import MeanIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Erdos137.Shift
open Real MeasureTheory Filter
open scoped Interval
noncomputable section

/-- Zero extension below the lower endpoint of the convolution. -/
def clipped (y : ℝ) := if 1 ≤ y then mertens y else 0

def remainder (t u : ℝ) := clipped (exp t / u)

theorem measurable_clipped : Measurable clipped :=
  measurable_mertens.piecewise measurableSet_Ici measurable_const

theorem clipped_le (y : ℝ) : |clipped y| ≤ 9 := by
  unfold clipped
  split
  · exact mertens_bound ‹_›
  · norm_num

theorem clipped_int (a b : ℝ) : IntervalIntegrable (fun t => clipped (exp t)) volume a b :=
  (intervalIntegrable_const (c:=(9:ℝ))).mono_fun'
    (measurable_clipped.comp measurable_exp).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using clipped_le (exp t))

theorem clipped_zero {a : ℝ} (ha : a ≤ 0) :
    (∫ t in (0:ℝ)..a, clipped (exp t)) = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
  intro h
  rw [Set.uIoc_of_ge ha] at h
  have hn : ¬ 1 ≤ exp t := (exp_lt_one_iff.mpr (lt_of_le_of_ne h.2 ht)).not_ge
  simp [clipped,hn]

theorem clipped_bound (a : ℝ) : |∫ t in (0:ℝ)..a, clipped (exp t)| ≤ 32 := by
  rcases le_total a 0 with ha | ha
  · rw [clipped_zero ha]; norm_num
  have he : (∫ t in (0:ℝ)..a, clipped (exp t)) = ∫ t in (0:ℝ)..a, mertens (exp t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    simp [clipped,one_le_exp_iff.mpr ht.1]
  rw [he]
  exact mean_bound ha

theorem remainder_formula {u : ℝ} (hu : 0 < u) (t : ℝ) :
    remainder t u = if u ≤ exp t then mertens (exp t/u) else 0 := by
  simp [remainder,clipped,one_le_div hu]

theorem remainder_integral (a b u : ℝ) :
    |∫ t in a..b, remainder t u| ≤ 64 := by
  by_cases hu : 0 < u
  · have he (t) : remainder t u = clipped (exp (t-log u)) := by
      rw [remainder,exp_sub,exp_log hu]
    simp_rw [he]
    rw [intervalIntegral.integral_comp_sub_right (f:=fun t => clipped (exp t)) (log u),
      ← intervalIntegral.integral_interval_sub_left (clipped_int 0 _) (clipped_int 0 _)]
    apply (abs_sub _ _).trans
    exact (add_le_add (clipped_bound _) (clipped_bound _)).trans (by norm_num)
  · have he (t) : remainder t u = 0 := by
      have hn : exp t/u ≤ 0 := div_nonpos_of_nonneg_of_nonpos (exp_pos _).le (le_of_not_gt hu)
      simp [remainder,clipped,show ¬1 ≤ exp t/u by linarith]
    simp only [he,intervalIntegral.integral_zero]
    norm_num

theorem log_substitution (g : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ y in a..b, g y/y) = ∫ t in log a..log b, g (exp t) := by
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=log a) (b:=log b) (f:=exp) (f':=exp) (g:=fun y => g y/y)
    continuous_exp.continuousOn (fun x _ => hasDerivAt_exp x) (fun x _ => (exp_pos x).le)
  simpa only [Function.comp_apply,div_mul_cancel₀ _ (exp_ne_zero _),exp_log ha,exp_log hb]
    using he.symm

theorem log_mean_bound {Y : ℝ} (hy : 1 ≤ Y) :
    |∫ y in (1:ℝ)..Y, mertens y/y| ≤ 32 := by
  rw [log_substitution mertens zero_lt_one (by linarith),log_one]
  exact mean_bound (log_nonneg hy)

theorem scaled_bound (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |∫ y in a..b, clipped (y/u)/y| ≤ 64 := by
  rw [log_substitution (fun y => clipped (y/u)) ha hb]
  exact remainder_integral _ _ _

end
end Erdos137.Shift
#print axioms Erdos137.Shift.log_mean_bound
#print axioms Erdos137.Shift.scaled_bound
