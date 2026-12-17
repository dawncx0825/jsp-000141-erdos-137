import ShiftPrimitive

namespace Erdos137.Shift
open MeasureTheory Real Filter Topology Set
noncomputable section

lemma integrand_int {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    Integrable (Function.uncurry (integrand a))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (Function.uncurry (integrand a)) := by
    unfold Function.uncurry integrand osc gaussIntegrand
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : Continuous (fun x => integrand a x t) := by
      unfold integrand osc gaussIntegrand
      fun_prop
    exact (h.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (row_value ha hc hs).1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change row a t = ∫ x in Ioc (0:ℝ) 1, ‖integrand a x t‖
  rw [← row_integral ha hc hs ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (Real.norm_of_nonneg (integrand_pos hx.2 ht)).symm

lemma gauss_row (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), integrand a x t) = osc a x * (-eulerMascheroniConstant - psi x) := by
  unfold integrand
  rw [integral_const_mul,gauss_value hx]

lemma psi_int {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    IntegrableOn (fun x => osc a x * psi x) (Ioc 0 1) := by
  have i := (integrand_int ha hc hs).integral_prod_left
  have h : IntegrableOn (fun x => osc a x * (-eulerMascheroniConstant - psi x)) (Ioc 0 1) := by
    refine i.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact gauss_row a hx.1
  have he (x : ℝ) : osc a x * psi x = osc a x * (-eulerMascheroniConstant) -
      osc a x * (-eulerMascheroniConstant - psi x) := by ring
  have h1 : Continuous (fun x => osc a x * (-eulerMascheroniConstant)) := by
    unfold osc; fun_prop
  simp_rw [he]
  exact (h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self).sub h

theorem psi_osc {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    (∫ x in Ioc (0:ℝ) 1, osc a x * psi x) = -eulerMascheroniConstant - log a := by
  have h := integral_integral_swap (f:=integrand a) (integrand_int ha hc hs)
  have h1 : Continuous (fun x => osc a x * (-eulerMascheroniConstant)) := by
    unfold osc; fun_prop
  have h2 : (∫ x in Ioc (0:ℝ) 1, osc a x * (-eulerMascheroniConstant) - osc a x * psi x) =
      log a := by
    rw [← (row_value ha hc hs).2]
    refine Eq.trans ?_ (h.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [gauss_row a hx.1,mul_sub]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact row_integral ha hc hs ht
  rw [integral_sub (h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (psi_int ha hc hs),
    integral_mul_const,← intervalIntegral.integral_of_le zero_le_one,osc_integral hs ha] at h2
  linarith

end
end Erdos137.Shift
#print axioms Erdos137.Shift.psi_osc
