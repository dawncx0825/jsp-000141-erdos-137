import ShiftSwap

namespace Erdos137.Shift
open MeasureTheory Real Filter Topology Set
noncomputable section

def logGamma (x : ℝ) := log (Real.Gamma x)

theorem logGamma_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt logGamma (psi x) x := by
  have hg := Complex.differentiableAt_Gamma (x:ℂ) (by
    intro n he
    have h := congrArg Complex.re he
    simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h : HasDerivAt Real.Gamma (deriv Complex.Gamma (x:ℂ)).re x := by
    simpa only [Complex.Gamma_ofReal,Complex.ofReal_re] using hg.hasDerivAt.real_of_complex
  unfold logGamma psi
  rw [Complex.digamma_def,logDeriv_apply,Complex.Gamma_ofReal,Complex.div_ofReal_re]
  exact h.log (Real.Gamma_pos_of_pos hx).ne'

theorem logGamma_shift {x : ℝ} (hx : 0 < x) :
    logGamma x = logGamma (x+1)-log x := by
  rw [logGamma,logGamma,Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

theorem logGamma_int : IntervalIntegrable logGamma volume 0 1 := by
  have h : ContinuousOn (fun x => logGamma (x+1)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact ((logGamma_deriv (show 0 < x+1 by linarith [hx.1])).continuousAt.comp (x:=x) (f:=fun y : ℝ => y+1)
      (continuousAt_id.add continuousAt_const)).continuousWithinAt
  apply (intervalIntegrable_congr_uIoo (g:=fun x => logGamma (x+1) - log x) ?_).mpr
  · exact h.intervalIntegrable.sub (by simp)
  rw [uIoo_of_le zero_le_one]
  exact fun x hx => logGamma_shift hx.1

lemma osc_deriv (a x : ℝ) : HasDerivAt (osc a) (a * sin (a*x)) x := by
  convert (((hasDerivAt_id' x).const_mul a).cos.const_sub 1) using 1
  · rfl
  ring

lemma left_zero (a : ℝ) : Tendsto (fun x => osc a x * logGamma x) (𝓝[>] 0) (𝓝 0) := by
  have h := (osc_deriv a 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have h0 : osc a 0 = 0 := by simp [osc]
  simp only [zero_add,h0,sub_zero,mul_zero,sin_zero,smul_eq_mul] at h
  have ht : Tendsto (fun x : ℝ => x*log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.continuousAt (x:=(0:ℝ))).continuousWithinAt
      (s:=Ioi 0) |>.tendsto
  have hu : Tendsto (fun x : ℝ => osc a x * logGamma (x+1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => osc a x * logGamma (x+1)) 0 :=
      (osc_deriv a _).continuousAt.mul
        ((logGamma_deriv (by norm_num : (0:ℝ) < 0+1)).continuousAt.comp (x:=0) (f:=fun y : ℝ => y+1)
          (continuousAt_id.add continuousAt_const))
    simpa [h0] using hc.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have hv := hu.sub (h.mul ht)
  rw [zero_mul,sub_zero] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [logGamma_shift hx']
  field_simp

theorem kummer_sine {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    a * (∫ x in (0:ℝ)..1, logGamma x * sin (a*x)) = eulerMascheroniConstant + log a := by
  let f := fun x => osc a x * logGamma x
  let g := fun x => a * (logGamma x * sin (a*x))
  let j := fun x => osc a x * psi x
  have hg : IntervalIntegrable g volume 0 1 :=
    (logGamma_int.mul_continuousOn (show ContinuousOn (fun x => sin (a*x)) _ by fun_prop)).const_mul _
  have hj : IntervalIntegrable j volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (psi_int ha hc hs)
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g x+j x) x := by
    convert (osc_deriv a x).mul (logGamma_deriv hx.1) using 1
    unfold g j
    ring
  have hr : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    have he : f 1 = 0 := by simp [f,osc,hc]
    rw [← he]
    exact ((osc_deriv a 1).continuousAt.mul
      (logGamma_deriv one_pos).continuousAt).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hd (hg.add hj) (left_zero a) hr
  have h' : ∫ x in (0:ℝ)..1, j x = -eulerMascheroniConstant - log a := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact psi_osc ha hc hs
  rw [intervalIntegral.integral_add hg hj,h'] at h
  unfold g at h
  rw [intervalIntegral.integral_const_mul] at h
  linarith

end
end Erdos137.Shift
#print axioms Erdos137.Shift.kummer_sine
