import ShiftPsi

namespace Erdos137.Shift
open MeasureTheory Real Filter Topology Set
noncomputable section

def osc (a x : ℝ) := 1-cos (a*x)
def row (a t : ℝ) := a^2/(t*(t^2+a^2)) - exp (-t)/(1-exp (-t))
def integrand (a x t : ℝ) := osc a x * gaussIntegrand x t

lemma integrand_pos {a x t : ℝ} (hx : x ≤ 1) (ht : 0 < t) : 0 ≤ integrand a x t := by
  refine mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (div_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))))
  nlinarith

lemma osc_integral {a : ℝ} (hs : sin a = 0) (ha : 0 < a) :
    (∫ x in (0:ℝ)..1, osc a x) = 1 := by
  have he : ∀ x : ℝ, HasDerivAt (fun x => x-sin (a*x)/a) (osc a x) x := by
    intro x
    have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_mul a).sin.div_const a)
    convert h using 1
    unfold osc
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    ((show Continuous (osc a) by unfold osc; fun_prop).intervalIntegrable _ _)]
  simp [hs]

def cosPrimitive (a t x : ℝ) := exp (-t*x) *
    ((-t)*cos (a*x) + a*sin (a*x))/(t^2+a^2)

lemma cosPrimitive_deriv (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (cosPrimitive a t) (exp (-t*x) * cos (a*x)) x := by
  have hx := hasDerivAt_id' x
  have h := (((hx.const_mul (-t)).exp).mul
    (((hx.const_mul a).cos.const_mul (-t)).add ((hx.const_mul a).sin.const_mul a))).div_const
      (t^2+a^2)
  convert h using 1
  · rfl
  simp only [Pi.add_apply]
  field_simp
  ring

lemma exp_osc {a t : ℝ} (hc : cos a = 1) (hs : sin a = 0) (ht : 0 < t) :
    (∫ x in (0:ℝ)..1, osc a x * exp (-x*t)) =
      (1-exp (-t))*a^2/(t*(t^2+a^2)) := by
  have h1 (x : ℝ) : HasDerivAt (fun x => exp (-t*x)/(-t) - cosPrimitive a t x)
      (osc a x * exp (-x*t)) x := by
    have he := ((((hasDerivAt_id' x).const_mul (-t)).exp).div_const (-t)).sub
      (cosPrimitive_deriv a ht x)
    convert he using 1
    rw [show -x*t= -t*x by ring]
    unfold osc
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
    ((show Continuous (fun x => osc a x * exp (-x*t)) by unfold osc; fun_prop).intervalIntegrable _ _)]
  simp only [cosPrimitive,mul_zero,mul_one,Real.exp_zero,Real.cos_zero,Real.sin_zero,hc,hs]
  field_simp
  ring

theorem row_integral {a t : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0)
    (ht : 0 < t) : (∫ x in Ioc (0:ℝ) 1, integrand a x t) = row a t := by
  have hi : Continuous (osc a) := by unfold osc; fun_prop
  have he (x : ℝ) : integrand a x t =
      (osc a x * exp (-x*t) - osc a x * exp (-t))/(1-exp (-t)) := by
    unfold integrand gaussIntegrand; ring
  have hn := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).ne'
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((show Continuous (fun x => osc a x * exp (-x*t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => osc a x * exp (-t)) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    osc_integral hs ha,exp_osc hc hs ht,row]
  field_simp

lemma row_pos {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    ∀ t ∈ Ioi (0:ℝ), 0 ≤ row a t := by
  intro t ht
  rw [← row_integral ha hc hs ht]
  exact setIntegral_nonneg measurableSet_Ioc fun x hx => integrand_pos hx.2 ht

end
end Erdos137.Shift
#print axioms Erdos137.Shift.row_integral
