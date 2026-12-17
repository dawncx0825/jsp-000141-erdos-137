import ArchEnergy

namespace Erdos137.Shift
open MeasureTheory Real Filter Topology Set Erdos137.Trace
noncomputable section

def psi (x : ℝ) := (Complex.digamma x).re

def piece (x : ℝ) (k : ℕ) (t : ℝ) :=
  exp (-((k:ℝ)+1)*t) - exp (-(x+((k:ℝ)+1))*t)

def gaussIntegrand (x t : ℝ) := (exp (-x*t) - exp (-t))/(1-exp (-t))

lemma piece_int {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (piece x k) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by have := Nat.cast_nonneg (α:=ℝ) k; linarith :
      -((k:ℝ)+1) < 0) 0).sub
    (integrableOn_exp_mul_Ioi (by have := Nat.cast_nonneg (α:=ℝ) k; linarith :
      -(x+((k:ℝ)+1)) < 0) 0)

lemma piece_value {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (∫ t in Ioi (0:ℝ), piece x k t) = (psiTerm k (x:ℂ)).re := by
  have h0 := Nat.cast_nonneg (α:=ℝ) k
  have h1 : -((k:ℝ)+1) < 0 := by linarith
  have h2 : -(x+((k:ℝ)+1)) < 0 := by linarith
  have he : psiTerm k (x:ℂ) = (((((k:ℝ)+1)⁻¹ - (x+((k:ℝ)+1))⁻¹):ℝ):ℂ) := by
    unfold psiTerm; push_cast; rfl
  unfold piece
  rw [integral_sub (integrableOn_exp_mul_Ioi h1 0) (integrableOn_exp_mul_Ioi h2 0),
    integral_exp_mul_Ioi h1,integral_exp_mul_Ioi h2,he,Complex.ofReal_re]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]

lemma piece_sum {x : ℝ} (hx : 0 < x) :
    Summable fun k => ∫ t in Ioi (0:ℝ), ‖piece x k t‖ := by
  have he (k : ℕ) : (∫ t in Ioi (0:ℝ), ‖piece x k t‖) = (psiTerm k (x:ℂ)).re := by
    rw [← piece_value hx]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht))))
  simp_rw [he]
  exact (Complex.hasSum_re (gaussLog_series (z:=(x:ℂ)) hx).2.1.hasSum).summable

lemma piece_geometric (x : ℝ) {t : ℝ} (ht : 0 < t) :
    exp (-x*t) - (∑' k, piece x k t) = gaussIntegrand x t := by
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos _).le h).mul_left
    (exp (-t)*(1-exp (-x*t)))
  have he (k : ℕ) : piece x k t = exp (-t)*(1-exp (-x*t))*exp (-t)^k := by
    unfold piece
    rw [← Real.exp_nat_mul, mul_sub,sub_mul,mul_one,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 2 <;> ring
  simp_rw [he]
  rw [hs.tsum_eq,gaussIntegrand]
  have hn := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem gauss_value {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), gaussIntegrand x t) = -eulerMascheroniConstant - psi x := by
  have hs := hasSum_integral_of_summable_integral_norm (F:=piece x) (μ:=volume.restrict (Ioi 0))
    (piece_int hx) (piece_sum hx)
  have hi : Integrable (fun t => ∑' k, piece x k t) (volume.restrict (Ioi 0)) := by
    by_contra h
    have hpos (k : ℕ) : 0 < ∫ t in Ioi (0:ℝ), piece x k t := by
      rw [piece_value hx]
      have he : psiTerm k (x:ℂ) = (((((k:ℝ)+1)⁻¹ - (x+((k:ℝ)+1))⁻¹):ℝ):ℂ) := by
        unfold psiTerm; push_cast; rfl
      rw [he,Complex.ofReal_re,sub_pos]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    have h' := hs.summable.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)
    rw [hs.tsum_eq,integral_undef h] at h'
    exact lt_irrefl _ h'
  have he : gaussIntegrand x =ᵐ[volume.restrict (Ioi 0)]
      fun t => exp (-x*t) - (∑' k, piece x k t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (piece_geometric x ht).symm
  rw [integral_congr_ae he,integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0) hi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hx),← hs.tsum_eq]
  simp_rw [piece_value hx]
  have h := (gaussLog_series (z:=(x:ℂ)) hx).2.1
  rw [(Complex.hasSum_re h.hasSum).tsum_eq,psi,digamma_series (by simpa using hx),
    Complex.sub_re,Complex.sub_re,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_re,
    mul_zero,Real.exp_zero]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.gauss_value
