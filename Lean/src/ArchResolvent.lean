import ArchRay

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate
noncomputable section

def resolvent (a b z t : ℝ) := pair a b 0 t / (vertical t + z)

lemma vertical_pos (t : ℝ) {z : ℝ} (hz : 0 ≤ z) : 1/2 ≤ ‖vertical t + z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [vertical,hz]

lemma vertical_ne (t : ℝ) {z : ℝ} (hz : 0 ≤ z) : vertical t + z ≠ 0 := by
  intro h
  have hu := vertical_pos t hz
  rw [h,norm_zero] at hu
  norm_num at hu

lemma resolvent_eq (a b t : ℝ) {z : ℝ} (hz : 0 < z) :
    resolvent a b z t = (pair a b 0 t - pair a b z t)/z := by
  have h0 := vertical_ne t (le_refl 0)
  have h1 := vertical_ne t hz.le
  have h2 : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  simp only [resolvent,pair,wave,Complex.ofReal_zero,add_zero] at h0 ⊢
  field_simp
  ring

lemma resolvent_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℝ} (hz : 0 < z) :
    Integrable (resolvent a b z) := by
  exact (((pair_int ha hb le_rfl).sub (pair_int ha hb hz.le)).div_const (z:ℂ)).congr
    (Eventually.of_forall fun t => (resolvent_eq a b t hz).symm)

lemma pair_base {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, pair a b 0 t) = (min a b:ℝ) := by
  rw [pair_value ha hb le_rfl]; simp

lemma resolvent_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℝ} (hz : 0 < z) :
    (∫ t, resolvent a b z t) =
      ((min a b * (1 - (min a b / a)^z/(z+1))/z:ℝ):ℂ) := by
  simp_rw [fun t => resolvent_eq a b t hz]
  rw [integral_div,integral_sub (pair_int ha hb le_rfl) (pair_int ha hb hz.le),
    pair_base ha hb,pair_value ha hb hz.le]
  push_cast
  ring

lemma resolvent_bound {z : ℝ} (hz : 0 ≤ z) (a b t : ℝ) :
    ‖resolvent a b z t‖ ≤ ‖pair a b 0 t‖ * 2 := by
  have h := vertical_pos t hz
  rw [resolvent,norm_div,div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (pair a b 0 t)]

lemma resolvent_zero_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z : ℝ => ∫ t, resolvent a b z t) (𝓝[>] 0)
      (𝓝 (∫ t, resolvent a b 0 t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖pair a b 0 t‖ * 2)
    ?_ ?_ ((pair_int ha hb le_rfl).norm.mul_const 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (resolvent_int ha hb hz).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Eventually.of_forall (resolvent_bound (le_of_lt hz) a b)
  filter_upwards with t
  exact (show ContinuousAt (fun z => resolvent a b z t) 0 from
    continuousAt_const.div (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
      (vertical_ne t le_rfl)).continuousWithinAt

theorem resolvent_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, resolvent a b 0 t) = ((min a b * (1-log (min a b / a)):ℝ):ℂ) := by
  let r := min a b / a
  have hr : 0 < r := div_pos (lt_min ha hb) ha
  have hd : HasDerivAt (fun z : ℝ => r^z/(z+1)) (log r-1) 0 := by
    have h := (HasDerivAt.const_rpow hr (hasDerivAt_id' (0:ℝ))).div
      ((hasDerivAt_id' (0:ℝ)).add_const 1) (by norm_num)
    simpa [Pi.div_def] using h
  have hl := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).neg.const_mul (min a b)
  rw [neg_sub] at hl
  refine tendsto_nhds_unique (resolvent_zero_limit ha hb)
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hl).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [resolvent_value ha hb hz]
  simp only [r,Function.comp_apply,zero_add,Real.rpow_zero,div_one,smul_eq_mul]
  congr 1
  ring

end
end Erdos137.Trace
#print axioms Erdos137.Trace.resolvent_zero
#print axioms Erdos137.Trace.resolvent_value
