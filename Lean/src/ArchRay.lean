import TraceApprox

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Set Filter Topology
open scoped ComplexConjugate
noncomputable section

/-- A reciprocal interval (0,a], with an auxiliary power to evaluate
each resolvent of the digamma series by Plancherel. -/
def ray (a z : ℝ) : ℝ → ℂ :=
  (Iic (log a)).indicator (fun x => (exp ((z+1/2)*x-z*log a):ℂ))

def wave (a z t : ℝ) := (a:ℂ)^(vertical t) / (vertical t+z)

theorem ray_l1 (a : ℝ) {z : ℝ} (hz : 0 ≤ z) : Integrable (ray a z) := by
  unfold ray
  simp_rw [Real.exp_sub,Complex.ofReal_div]
  apply IntegrableOn.integrable_indicator _ measurableSet_Iic
  unfold IntegrableOn
  exact Integrable.div_const
    (Integrable.ofReal (integrableOn_exp_mul_Iic (by linarith : 0 < z+1/2) (log a))) _

theorem ray_l2 (a : ℝ) {z : ℝ} (hz : 0 ≤ z) : MemLp (ray a z) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (ray_l1 a hz).aestronglyMeasurable]
  have he : (fun x => ‖ray a z x‖^2) = (Iic (log a)).indicator
      (fun x => exp ((2*z+1)*x)/exp (2*z*log a)) := by
    funext x
    by_cases hx : x ∈ Iic (log a)
    · rw [ray,indicator_of_mem hx,indicator_of_mem hx,Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,sq,← Real.exp_add,← Real.exp_sub]
      congr 1
      ring
    simp [ray,hx]
  rw [he]
  apply IntegrableOn.integrable_indicator _ measurableSet_Iic
  exact Integrable.div_const (integrableOn_exp_mul_Iic (by linarith : 0 < 2*z+1) (log a)) _

theorem ray_fourier {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    𝓕 (ray a z) = wave a z := by
  funext t
  have h : 0 < (vertical t + z).re := by simp [vertical]; linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  trans ∫ x, (Iic (log a)).indicator (fun x : ℝ =>
     Complex.exp ((vertical t+z)*x) / Complex.exp (z*(log a:ℂ))) x
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Iic (log a)
    · rw [ray,indicator_of_mem hx,indicator_of_mem hx,smul_eq_mul,Complex.ofReal_exp,
        ← Complex.exp_add,← Complex.exp_sub,vertical]
      push_cast
      congr 1
      ring
    simp [ray,hx]
  rw [integral_indicator measurableSet_Iic,integral_div,integral_exp_mul_complex_Iic h,
    div_right_comm,← Complex.exp_sub,wave,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),← Complex.ofReal_log ha.le]
  congr 2
  ring

def pair (a b z t : ℝ) := wave a z t * conj (wave b 0 t)

theorem pair_int {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) :
    Integrable (pair a b z) := by
  unfold pair
  rw [← ray_fourier ha hz,← ray_fourier hb le_rfl]
  exact product_integrable (ray_l1 b le_rfl) (ray_l2 b le_rfl) (ray_l1 a hz) (ray_l2 a hz)

theorem pair_value {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) :
    (∫ t, pair a b z t) = ((min a b * (min a b / a)^z / (z+1):ℝ):ℂ) := by
  unfold pair
  rw [← ray_fourier ha hz,← ray_fourier hb le_rfl,plancherel_pair
    (ray_l1 b le_rfl) (ray_l2 b le_rfl) (ray_l1 a hz) (ray_l2 a hz)]
  have hp := lt_min ha hb
  have hl : log (min a b) = min (log a) (log b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (Real.log_le_log ha h)]
    rw [min_eq_right h,min_eq_right (Real.log_le_log hb h)]
  trans ∫ x, ((Iic (log (min a b))).indicator
    (fun x => exp ((z+1)*x)/exp (z*log a)) x : ℝ)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [ray,hl,indicator,mem_Iic,le_min_iff]
    split_ifs <;> simp_all only [Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_zero,
      map_zero,mul_zero,zero_mul]
    all_goals try tauto
    rw [← Complex.ofReal_mul,← Real.exp_add,← Complex.ofReal_div,← Real.exp_sub]
    congr 2
    ring
  rw [integral_complex_ofReal,integral_indicator measurableSet_Iic,integral_div,
    integral_exp_mul_Iic (by positivity),div_right_comm,← Real.exp_sub,
    Real.rpow_def_of_pos (div_pos hp ha),Real.log_div hp.ne' ha.ne']
  conv_rhs => arg 1; lhs; lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add]
  congr 3
  ring

end
end Erdos137.Trace
#print axioms Erdos137.Trace.pair_value
