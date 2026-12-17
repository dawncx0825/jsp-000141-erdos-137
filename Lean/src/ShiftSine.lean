import ShiftKummer

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
noncomputable section

def signal (x : ℝ) :=
  (logGamma (1-x)-logGamma x)/2 + Trace.gammaZero*(1/2-x)

lemma signal_reflect (x : ℝ) : signal (1-x) = -signal x := by
  simp only [signal,sub_sub_cancel]
  ring

lemma sine_reflect {a : ℝ} (hc : cos a = 1) (hs : sin a = 0) (x : ℝ) :
    sin (a*(1-x)) = -sin (a*x) := by
  rw [mul_sub,mul_one,Real.sin_sub,hc,hs,zero_mul,one_mul,zero_sub]

lemma cosine_reflect {a : ℝ} (hc : cos a = 1) (hs : sin a = 0) (x : ℝ) :
    cos (a*(1-x)) = cos (a*x) := by
  rw [mul_sub,mul_one,Real.cos_sub,hc,hs,zero_mul,one_mul,add_zero]

lemma saw_sine {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    a*(∫ x in (0:ℝ)..1, (1/2-x)*sin (a*x)) = 1 := by
  let G := fun x => (x-1/2)*cos (a*x) - sin (a*x)/a
  have hd (x : ℝ) : HasDerivAt G (a*((1/2-x)*sin (a*x))) x := by
    have h := (hasDerivAt_id' x).const_mul a
    convert (((hasDerivAt_id' x).sub_const (1/2)).mul h.cos).sub (h.sin.div_const a) using 1
    field_simp
    ring
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((show Continuous (fun x => a*((1/2-x)*sin (a*x))) by fun_prop).intervalIntegrable _ _)]
  simp [G,hc,hs]

lemma signal_int : IntervalIntegrable signal volume 0 1 := by
  have hr : IntervalIntegrable (fun x => logGamma (1-x)) volume 0 1 := by
    simpa using (logGamma_int.comp_sub_left 1).symm
  exact ((hr.sub logGamma_int).div_const 2).add
    ((show Continuous (fun x : ℝ => Trace.gammaZero*(1/2-x)) by fun_prop).intervalIntegrable _ _)

lemma signal_cont {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt signal x := by
  have h1 : ContinuousAt (fun y => logGamma (1-y)) x :=
    (logGamma_deriv (sub_pos.mpr hx.2)).continuousAt.comp (x:=x) (f:=fun y => 1-y)
      (by fun_prop)
  exact ((h1.sub (logGamma_deriv hx.1).continuousAt).div_const 2).add
    (show ContinuousAt (fun y => Trace.gammaZero*(1/2-y)) x by fun_prop)

lemma signal_mean : (∫ x in (0:ℝ)..1, signal x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) signal 1
  simp only [signal_reflect,intervalIntegral.integral_neg,sub_self,sub_zero] at h
  linarith

lemma signal_cos {a : ℝ} (hc : cos a = 1) (hs : sin a = 0) :
    (∫ x in (0:ℝ)..1, signal x * cos (a*x)) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun x => signal x * cos (a*x)) 1
  simp only [signal_reflect,cosine_reflect hc hs,neg_mul,intervalIntegral.integral_neg,
    sub_self,sub_zero] at h
  linarith

lemma signal_sin {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    a*(∫ x in (0:ℝ)..1, signal x * sin (a*x)) = log (2*π) - log a := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun x => logGamma x * sin (a*x)) 1
  simp only [sine_reflect hc hs,mul_neg,intervalIntegral.integral_neg,sub_self,sub_zero] at h
  have hr : IntervalIntegrable (fun x => logGamma (1-x)) volume 0 1 := by
    simpa using (logGamma_int.comp_sub_left 1).symm
  have ht := (show Continuous (fun x : ℝ => sin (a*x)) by fun_prop).continuousOn
    (s:=uIcc 0 1)
  have he (x : ℝ) : signal x * sin (a*x) =
      (logGamma (1-x)*sin (a*x) - logGamma x*sin (a*x))/2 +
      Trace.gammaZero*((1/2-x)*sin (a*x)) := by unfold signal; ring
  have h1 : IntervalIntegrable (fun x => (logGamma (1-x)*sin (a*x) -
      logGamma x*sin (a*x))/2) volume 0 1 :=
    ((hr.mul_continuousOn ht).sub (logGamma_int.mul_continuousOn ht)).div_const 2
  have h2 : Continuous (fun x : ℝ => Trace.gammaZero*((1/2-x)*sin (a*x))) := by fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_add h1 (h2.intervalIntegrable _ _),intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hr.mul_continuousOn ht) (logGamma_int.mul_continuousOn ht),
    intervalIntegral.integral_const_mul,Trace.gammaZero]
  linear_combination -a/2 * h - kummer_sine ha hc hs +
    (eulerMascheroniConstant+log (2*π))*saw_sine ha hc hs

def freq (k : ℕ) : ℝ := k*(2*π)

lemma freq_sin (k : ℕ) : sin (freq k) = 0 := by
  rw [freq,← mul_assoc,show (k:ℝ)*2 = ((↑(k*2:ℕ)):ℝ) by push_cast; rfl]
  exact Real.sin_nat_mul_pi _

theorem coeff_sin {k : ℕ} (hk : 0 < k) :
    freq k*(∫ x in (0:ℝ)..1, signal x * sin (freq k*x)) = -log k := by
  rw [signal_sin (a:=freq k) (by unfold freq; positivity) (Real.cos_nat_mul_two_pi k) (freq_sin k),
    freq,Real.log_mul (by positivity : (k:ℝ) ≠ 0) (by positivity : 2*π ≠ 0)]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.coeff_sin
#print axioms Erdos137.Shift.signal_cos
