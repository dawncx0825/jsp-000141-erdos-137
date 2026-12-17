import GeomGammaBound
import TraceCritical
import TraceFourier

namespace Erdos137.Trace
open Complex Filter Topology
open scoped Real
noncomputable section

theorem digamma_continuousAt {z : ℂ} (hz : 0 < z.re) : ContinuousAt digamma z := by
  have hp {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(n:ℂ) := by
    intro he
    rw [he,neg_re,natCast_re] at hs
    exact hs.not_ge (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hd : DifferentiableOn ℂ Gamma {s : ℂ | 0 < s.re} :=
    fun s hs => (differentiableAt_Gamma s (hp hs)).differentiableWithinAt
  have ha : AnalyticAt ℂ Gamma z :=
    hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) z hz
  exact ha.deriv.continuousAt.div ha.continuousAt (Gamma_ne_zero (hp hz))

theorem vertical_half_re (t : ℝ) : (vertical t / 2).re = 1/4 := by
  norm_num [vertical,div_ofNat_re]

theorem reflect_vertical (t : ℝ) : 1 - vertical t = vertical (-t) := by
  rw [vertical,vertical,ofReal_neg]
  ring

theorem vertical_kernel_continuous : Continuous (fun t : ℝ => kernel (vertical t)) := by
  have hc : Continuous (fun t : ℝ => vertical t / 2) := by unfold vertical; fun_prop
  have h : Continuous (fun t : ℝ => digamma (vertical t / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (digamma_continuousAt (z:=vertical t/2)
      (by rw [vertical_half_re];norm_num)).comp (f:=fun u : ℝ => vertical u/2) (x:=t) (hc.continuousAt (x:=t))
  exact (h.sub continuous_const).div_const 2

theorem kernel_continuous :
    Continuous (fun t : ℝ => (kernel (vertical t)+kernel (1-vertical t))/2) := by
  simp_rw [reflect_vertical]
  exact (vertical_kernel_continuous.add
    (vertical_kernel_continuous.comp continuous_neg)).div_const 2

theorem vertical_half_bound (t : ℝ) :
    ‖vertical t/2‖ ≤ 1/4+4*|t| := by
  rw [norm_div,vertical]
  refine le_trans (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)) ?_
  simp only [norm_div,norm_one,norm_mul,norm_ofNat,norm_I,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_le_four,abs_nonneg t]

theorem vertical_kernel_bound (t : ℝ) :
    ‖kernel (vertical t)‖ ≤ 12*(1+Real.log (1+|t|)) := by
  have hπ : ‖log (π:ℂ)‖ ≤ 3 := by
    rw [← ofReal_log Real.pi_pos.le,norm_real,Real.norm_of_nonneg
      (Real.log_nonneg (by linarith [Real.one_le_pi_div_two]))]
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_le_four]
  have hlog : Real.log (1+‖vertical t/2‖) ≤ 4+Real.log (1+|t|) := by
    have h : 1+‖vertical t/2‖ ≤ 5*(1+|t|) := by linarith [vertical_half_bound t,abs_nonneg t]
    refine (Real.log_le_log (by positivity) h).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))]
  have hb := digamma_bound (vertical_half_re t).ge
  have h0 := Real.log_nonneg (show 1 ≤ 1+|t| by linarith [abs_nonneg t])
  rw [kernel,norm_div,norm_ofNat]
  linarith [norm_sub_le (digamma (vertical t/2)) (log (π:ℂ))]

theorem kernel_log_bound (t : ℝ) :
    ‖(kernel (vertical t)+kernel (1-vertical t))/2‖ ≤ 12*(1+Real.log (1+|t|)) := by
  have h := vertical_kernel_bound (-t)
  rw [abs_neg] at h
  rw [reflect_vertical,norm_div,norm_ofNat]
  linarith [vertical_kernel_bound t,norm_add_le (kernel (vertical t)) (kernel (vertical (-t)))]

theorem kernel_ball {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T) :
    ‖(kernel (vertical t)+kernel (1-vertical t))/2‖ ≤ 72*T^(1/4:ℝ) := by
  have hpos : 0 < T := by linarith
  have hl := Real.log_le_log (by positivity : 0 < 1+|t|) (show 1+|t| ≤ 2*T by linarith)
  rw [Real.log_mul (by norm_num) hpos.ne'] at hl
  apply (kernel_log_bound t).trans
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)),
    Real.log_le_rpow_div hpos.le (by norm_num : 0 < (1/4:ℝ)),
    Real.one_le_rpow hT (by norm_num : 0 ≤ (1/4:ℝ))]

theorem kernel_growth {t : ℝ} (ht : 1 ≤ |t|) :
    ‖(kernel (vertical t)+kernel (1-vertical t))/2‖ ≤ 72*|t|^(1/4:ℝ) :=
  kernel_ball ht le_rfl

end
end Erdos137.Trace
#print axioms Erdos137.Trace.kernel_continuous
#print axioms Erdos137.Trace.kernel_log_bound
#print axioms Erdos137.Trace.kernel_ball
#print axioms Erdos137.Trace.kernel_growth
