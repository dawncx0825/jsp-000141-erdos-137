import TraceMass
import GeomKernel

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Set
open scoped ComplexConjugate
noncomputable section

def discrepancy (X : ℕ) (t : ℝ) := ‖𝓕 (line traceF) t - 𝓕 (line (cut X)) t‖ *
    (‖𝓕 (line traceF) t‖ + ‖𝓕 (line (cut X)) t‖)

lemma disc_int (X : ℕ) : Integrable (discrepancy X) := by
  have f := transform_Lp traceF_l1 traceF_l2
  have g := transform_Lp (cut_l1 X) (cut_l2 X)
  exact (f.sub g).norm.integrable_mul (f.norm.add g.norm)

lemma cauchy_mass {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    {a b : ℝ} (ha : (∫ t, ‖f t‖^2) ≤ a) (hb : (∫ t, ‖g t‖^2) ≤ b) :
    (∫ t, ‖f t‖ * ‖g t‖) ≤ √a * √b := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f:=f) (g:=g) (μ:=volume) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem disc_bound {X : ℕ} (hX : 1 ≤ X) :
    (∫ t, discrepancy X t) ≤ 128 / √X := by
  have f := transform_Lp traceF_l1 traceF_l2
  have g := transform_Lp (cut_l1 X) (cut_l2 X)
  have h1 := cauchy_mass (f.sub g) f (mass_difference hX) traceF_mass
  have h2 := cauchy_mass (f.sub g) g (mass_difference hX) (cut_mass X)
  have hs : √(64:ℝ) = 8 := by rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num)]
  simp only [discrepancy,mul_add]
  rw [integral_add]
  · refine (add_le_add h1 h2).trans ?_
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 64),hs]
    exact le_of_eq (by ring)
  · exact (f.sub g).norm.integrable_mul f.norm
  · exact (f.sub g).norm.integrable_mul g.norm

lemma disc_nonneg (X : ℕ) (t : ℝ) : 0 ≤ discrepancy X t := by
  unfold discrepancy; positivity

lemma prod_diff (m a b : ℂ) :
    ‖m*b*conj b - m*a*conj a‖ ≤ ‖m‖ * (‖a-b‖ * (‖a‖+‖b‖)) := by
  rw [show m*b*conj b - m*a*conj a = -(m*(a-b)*conj a) - m*b*conj (a-b) by
    rw [map_sub]; ring]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_neg,norm_mul,RCLike.norm_conj]
  exact le_of_eq (by ring)

theorem low_bound {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T) (X : ℕ) :
    ‖spectralCut X t - spectral t‖ ≤ 72*T^(1/4:ℝ) * discrepancy X t :=
  (prod_diff (multiplier t) (𝓕 (line traceF) t) (𝓕 (line (cut X)) t)).trans
    (mul_le_mul_of_nonneg_right (kernel_ball hT ht) (disc_nonneg X t))

end
end Erdos137.Trace
#print axioms Erdos137.Trace.disc_bound
#print axioms Erdos137.Trace.low_bound
