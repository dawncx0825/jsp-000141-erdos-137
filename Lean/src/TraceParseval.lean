import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.MellinInversion

namespace Erdos137.Trace
open MeasureTheory SchwartzMap FourierTransform
open scoped ContDiff ComplexConjugate ComplexInnerProductSpace
noncomputable section

theorem transform_coe {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (fun x : ℝ => (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num)
  · have hc : Continuous (𝓕 f) := by
      exact VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hf
    exact hc.locallyIntegrable
  intro g hg hk
  have hk' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hk.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hk'.toSchwartzMap hg'
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) φ := by simp [φ]
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕 φ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕 φ x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, φ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner φ.integrable hf
    _ = _ := by simp [φ]

theorem plancherel_pair {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    (∫ x, 𝓕 g x * conj (𝓕 f x)) = ∫ x, g x * conj (f x) := by
  have he := Lp.inner_fourier_eq (hf₂.toLp f) (hg₂.toLp g)
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [transform_coe hf hf₂,transform_coe hg hg₂] with x hx hy
    rw [hx,hy,RCLike.inner_apply]
  · apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp,hg₂.coeFn_toLp] with x hx hy
    rw [hx,hy,RCLike.inner_apply]

end
end Erdos137.Trace
#print axioms Erdos137.Trace.plancherel_pair
