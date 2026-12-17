import MeanTest

namespace Erdos137.Shift
open Real MeasureTheory Filter Finset
open scoped Interval Topology
noncomputable section

variable {w : ℝ → ℝ}

theorem test_integrable (hw : Integrable w) (t : ℝ) :
    Integrable (fun u => w u * remainder t u) := by
  have hm : Measurable (remainder t) :=
    measurable_clipped.comp (measurable_const.div measurable_id)
  apply (hw.abs.mul_const 9).mono' (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with u
  change ‖w u * remainder t u‖ ≤ |w u| * 9
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (clipped_le _) (abs_nonneg _)

theorem test_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → ℝ → ℝ)
    (hw : ∀ i ∈ s, Integrable (w i)) (t : ℝ) :
    (∑ i ∈ s, c i * test (w i) t) = test (fun u => ∑ i ∈ s, c i * w i u) t := by
  unfold test
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum s (fun i hi => (test_integrable (hw i hi) t).const_mul (c i))]
  simp_rw [integral_const_mul]

theorem test_small (hw : Integrable w) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ≥ a, test w t ≤ ε := by
  let C := 64 * ∫ u, |w u|
  let b := a + (|C|+1)/ε
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  by_contra! h
  have he := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (test_int hw a b) (fun t ht => (h t ht.1).le)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show (b-a)*ε = |C|+1 by unfold b; rw [add_sub_cancel_left,div_mul_cancel₀ _ hε.ne'] ] at he
  have hb : |C|+1 ≤ C := he.trans ((le_abs_self _).trans (test_bound hw hab))
  linarith [le_abs_self C]

/-- A single arbitrarily large cutoff controls the signed total. -/
theorem test_frequently (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ X : ℝ in atTop, test w (log X) ≤ ε := by
  rw [frequently_atTop]
  intro A
  obtain ⟨t,ht,h⟩ := test_small hw (log (max A 1)) hε
  have ha : 0 < max A 1 := by positivity
  exact ⟨exp t,(le_max_left A 1).trans ((log_le_iff_le_exp ha).mp ht),by rwa [log_exp]⟩

theorem common_cutoff {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → ℝ → ℝ)
    (hw : ∀ i ∈ s, Integrable (w i)) {g r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ᶠ X : ℝ in atTop, g X ≤ (∑ i ∈ s, c i * test (w i) (log X)) + r X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ X in atTop, g X ≤ ε := by
  have hi : Integrable (fun u => ∑ i ∈ s, c i * w i u) :=
    integrable_finsetSum _ (fun i hi => (hw i hi).const_mul _)
  have hf := test_frequently hi (half_pos hε)
  have he := hr.eventually (gt_mem_nhds (half_pos hε))
  refine (hf.and_eventually (hg.and he)).mono ?_
  rintro X ⟨ht,hx,hx'⟩
  change r X < ε/2 at hx'
  rw [test_sum s c w hw] at hx
  linarith

end
end Erdos137.Shift
#print axioms Erdos137.Shift.common_cutoff
