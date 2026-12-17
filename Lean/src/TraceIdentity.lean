import TraceFourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section

def density (u : ℝ) := centered u * (carry u:ℝ) / u^2

lemma density_log (x : ℝ) :
    |(-Real.exp (-x))| • ((density (Real.exp (-x))):ℂ) = line loss x * line traceF x := by
  rw [abs_neg,abs_of_pos (Real.exp_pos _),line,line,traceF_eq,loss,density]
  simp only [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  have he : (Real.exp (x/2):ℂ)^2 * (Real.exp (-x):ℂ) = 1 := by
    norm_cast
    rw [sq,← Real.exp_add,← Real.exp_add,show x/2+x/2+ -x=0 by ring, Real.exp_zero]
  have hn : (Real.exp (-x):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-x)).ne'
  field_simp
  linear_combination -((centered (Real.exp (-x)):ℂ) * (carry (Real.exp (-x)):ℂ)) * he

private lemma substitution :
    (Real.exp ∘ Neg.neg '' univ = Ioi 0) ∧
    (∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x) ∧
    univ.InjOn (Real.exp ∘ Neg.neg) := by
  refine ⟨?_,?_,Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)⟩
  · rw [Set.image_comp,Set.image_univ_of_surjective neg_surjective,Set.image_univ,Real.range_exp]
  · intro x _
    exact mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

theorem density_integrable : IntegrableOn density (Ioi 0) := by
  have h : Integrable (fun x => line loss x * line traceF x) := by
    have hi := L2.integrable_inner (𝕜:=ℂ) (traceF_l2.toLp _) (loss_l2.toLp _)
    apply hi.congr
    filter_upwards [traceF_l2.coeFn_toLp,loss_l2.coeFn_toLp] with x hf hg
    rw [hf,hg,RCLike.inner_apply]
    have hq : conj (line traceF x) = line traceF x := by
      rw [line,traceF_eq,← Complex.coe_smul,smul_eq_mul,map_mul,Complex.conj_ofReal]
      simp
    rw [hq]
  have hi : IntegrableOn (fun x => (density x:ℂ)) (Ioi 0) := by
    rw [← substitution.1,integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ substitution.2.1 substitution.2.2]
    simp only [Function.comp_apply,density_log,integrableOn_univ]
    exact h
  simpa using hi.re

theorem arch_identity : (∫ t : ℝ, spectral t) = ((∫ u in Ioi (1:ℝ), density u):ℝ) := by
  rw [spectral_value,← integral_complex_ofReal]
  have hd : ∫ u in Ioi (0:ℝ), (density u:ℂ) = ∫ x, line loss x * line traceF x := by
    rw [← substitution.1,integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ substitution.2.1 substitution.2.2]
    simp only [Function.comp_apply,density_log,setIntegral_univ]
  rw [← hd,← integral_Ici_eq_integral_Ioi (x:=(1:ℝ))]
  have h0 (u : ℝ) (hu : u < 1) : (density u:ℂ) = 0 := by
    simp [density,carry,Nat.floor_eq_zero.mpr hu]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ici (1:ℝ)) (fun t ht => h0 t (lt_of_not_ge ht))]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    h0 t (lt_of_le_of_lt (le_of_not_gt ht) zero_lt_one))

theorem density_limit :
    Tendsto (fun X : ℕ => ∫ u in (1:ℝ)..(X:ℝ), density u) atTop
      (𝓝 (∫ t : ℝ, spectral t).re) := by
  rw [arch_identity,Complex.ofReal_re]
  exact intervalIntegral_tendsto_integral_Ioi 1
    (density_integrable.mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_natCast_atTop_atTop

end
end Erdos137.Trace
#print axioms Erdos137.Trace.arch_identity
#print axioms Erdos137.Trace.density_limit
