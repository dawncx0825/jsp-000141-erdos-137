import TraceLow
import TraceHigh

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Set Filter Topology
open scoped ComplexConjugate
noncomputable section

theorem spectral_int : Integrable spectral := by
  have h1 := product_integrable traceF_l1 traceF_l2 loss_l1 loss_l2
  have h2 := product_integrable loss_l1 loss_l2 traceF_l1 traceF_l2
  unfold spectral
  simp_rw [← transform_product]
  exact (h1.add h2).div_const _

lemma spectralCut_continuous (X : ℕ) : Continuous (spectralCut X) := by
  have hf : Continuous (𝓕 (line (cut X))) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (cut_l1 X)
  have hk : Continuous multiplier := kernel_continuous
  unfold spectralCut
  fun_prop

def band (T : ℝ) := {t : ℝ | |t| ≤ T}

lemma band_meas (T : ℝ) : MeasurableSet (band T) :=
  measurableSet_le (by fun_prop) measurable_const

def errorMajorant (X : ℕ) (T t : ℝ) :=
  72*T^(1/4:ℝ) * discrepancy X t + 165888 * X * bothTails T t

lemma majorant_int {T : ℝ} (hT : 1 ≤ T) (X : ℕ) : Integrable (errorMajorant X T) :=
  ((disc_int X).const_mul _).add ((tails_int (zero_lt_one.trans_le hT)).const_mul _)

lemma majorant_norm {T : ℝ} (hT : 1 ≤ T) {X : ℕ} (hX : 1 ≤ X) (t : ℝ) :
    ‖spectralCut X t - (band T).indicator spectral t‖ ≤ errorMajorant X T t := by
  unfold errorMajorant
  by_cases h : |t| ≤ T
  · rw [indicator_of_mem (show t ∈ band T from h)]
    refine le_add_of_le_of_nonneg (low_bound hT h X) ?_
    exact mul_nonneg (by positivity) (add_nonneg (half_nonneg (zero_lt_one.trans_le hT) _)
      (half_nonneg (zero_lt_one.trans_le hT) _))
  rw [indicator_of_notMem (show t ∉ band T from h),sub_zero]
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (disc_nonneg X t))
    (high_bound hT (lt_of_not_ge h) hX)

theorem spectralCut_int {X : ℕ} (hX : 1 ≤ X) : Integrable (spectralCut X) := by
  have hb := spectral_int.indicator (band_meas 1)
  have h : Integrable (spectralCut X - (band 1).indicator spectral) :=
    (majorant_int le_rfl X).mono' ((spectralCut_continuous X).aestronglyMeasurable.sub
      hb.aestronglyMeasurable) (Eventually.of_forall (majorant_norm le_rfl hX))
  simpa using h.add hb

theorem approximation {T : ℝ} (hT : 1 ≤ T) {X : ℕ} (hX : 1 ≤ X) :
    ‖(∫ t, spectralCut X t) - (∫ t in band T, spectral t)‖ ≤
      72*T^(1/4:ℝ) * (128 / √X) + 165888 * X * (8/3 * T^(-3/4:ℝ)) := by
  rw [← integral_indicator (band_meas T),← integral_sub (spectralCut_int hX)
    (spectral_int.indicator (band_meas T))]
  refine (norm_integral_le_of_norm_le (majorant_int hT X)
    (Eventually.of_forall (majorant_norm hT hX))).trans ?_
  have hp := zero_lt_one.trans_le hT
  unfold errorMajorant
  rw [integral_add,integral_const_mul,integral_const_mul,tails_mass hp]
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (disc_bound hX) (by positivity)) _
  · exact (disc_int X).const_mul _
  · exact (tails_int hp).const_mul _

theorem approximation_seq {m : ℕ} (hm : 1 ≤ m) :
    ‖(∫ t, spectralCut (m^8) t) - (∫ t in band ((m:ℝ)^12), spectral t)‖ ≤
      451584 / m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le hm'
  refine (approximation (one_le_pow₀ (n:=12) hm') (one_le_pow₀ hm)).trans ?_
  have h1 : ((m:ℝ)^12)^(1/4:ℝ) = (m:ℝ)^3 := by
    rw [← Real.rpow_natCast_mul hp.le,show (↑(12:ℕ):ℝ)*(1/4) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  have h2 : ((m:ℝ)^12)^(-3/4:ℝ) = ((m:ℝ)^9)⁻¹ := by
    rw [← Real.rpow_natCast_mul hp.le,show (↑(12:ℕ):ℝ)*(-3/4) = -↑(9:ℕ) by norm_num,
      Real.rpow_neg hp.le,Real.rpow_natCast]
  have h3 : √((m:ℝ)^8) = (m:ℝ)^4 := by
    rw [show (m:ℝ)^8 = ((m:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [Nat.cast_pow,h1,h2,h3]
  exact le_of_eq (by field_simp; ring)

end
end Erdos137.Trace
#print axioms Erdos137.Trace.approximation_seq
#print axioms Erdos137.Trace.spectralCut_int
