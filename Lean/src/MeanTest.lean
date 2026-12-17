import MeanTranslate
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos137.Shift
open Real MeasureTheory Filter
open scoped Interval Topology
noncomputable section

def test (w : ℝ → ℝ) (t : ℝ) := ∫ u, w u * remainder t u

variable {w : ℝ → ℝ}

theorem test_prod (hw : Integrable w) (a b : ℝ) :
    Integrable (Function.uncurry (fun t u => w u * remainder t u))
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have h := hw.comp_snd μ
  have hm : Measurable (fun z : ℝ × ℝ => remainder z.1 z.2) :=
    measurable_clipped.comp ((measurable_exp.comp measurable_fst).div measurable_snd)
  apply (h.norm.mul_const 9).mono' (h.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with z
  change ‖w z.2 * remainder z.1 z.2‖ ≤ ‖w z.2‖ * 9
  rw [norm_mul,Real.norm_eq_abs (remainder ..)]
  exact mul_le_mul_of_nonneg_left (clipped_le _) (norm_nonneg _)

theorem test_int (hw : Integrable w) (a b : ℝ) :
    IntervalIntegrable (test w) volume a b :=
  ⟨(test_prod hw a b).integral_prod_left,(test_prod hw b a).integral_prod_left⟩

theorem test_swap (hw : Integrable w) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, test w t) = ∫ u, w u * (∫ t in a..b, remainder t u) := by
  unfold test
  rw [intervalIntegral.integral_of_le hab,integral_integral_swap (test_prod hw a b)]
  simp_rw [intervalIntegral.integral_of_le hab,integral_const_mul]

theorem test_bound (hw : Integrable w) {a b : ℝ} (hab : a ≤ b) :
    |∫ t in a..b, test w t| ≤ 64 * ∫ u, |w u| := by
  rw [test_swap hw hab,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.abs.const_mul 64)
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (remainder_integral _ _ _) (abs_nonneg _)

theorem test_tendsto (hw : Integrable w) (a : ℝ) :
    Tendsto (fun T => (∫ t in a..T, test w t)/T) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => (64 * ∫ u, |w u|)/T) atTop (𝓝 0) :=    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop a,eventually_gt_atTop (0:ℝ)] with T hT ht
  simp only [norm_div,Real.norm_eq_abs,abs_of_pos ht]
  exact div_le_div_of_nonneg_right (test_bound hw hT) ht.le

end
end Erdos137.Shift
#print axioms Erdos137.Shift.test_tendsto
