import TraceCut

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Set
open scoped ComplexConjugate
noncomputable section

theorem fourier_diff {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f-g) = 𝓕 f - 𝓕 g := by
  have h : 𝓕 (f-g+g) = 𝓕 (f-g) + 𝓕 g :=
    VectorFourier.fourierIntegral_add (L:=innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner (hf.sub hg) hg
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem transform_mass {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (∫ t : ℝ, ‖𝓕 f t‖^2) = ∫ x : ℝ, ‖f x‖^2 := by
  have h := plancherel_pair hf hf₂ hf hf₂
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem transform_Lp {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq (transform_coe hf hf₂)

lemma traceF_pt (x : ℝ) : ‖line traceF x‖^2 ≤ 64 * exp x := by
  rw [line,norm_smul,Real.norm_of_nonneg (exp_pos _).le,traceF_eq,Complex.norm_natCast,mul_pow,
    sq,← Real.exp_add,show x/2+x/2=x by ring,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [show (carry (exp (-x)):ℝ) ≤ 8 by exact_mod_cast carryBound _]) (exp_pos _).le

lemma traceF_mass : (∫ t : ℝ, ‖𝓕 (line traceF) t‖^2) ≤ 64 := by
  rw [transform_mass traceF_l1 traceF_l2]
  have he := (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (he.const_mul 64) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · simp only [indicator,mem_Iic]
    split
    · exact traceF_pt x
    next h =>
      have hx : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      simp [line,zeroF hx]
  rw [integral_const_mul,integral_indicator measurableSet_Iic,integral_exp_Iic_zero,mul_one]

theorem cut_mass (X : ℕ) : (∫ t : ℝ, ‖𝓕 (line (cut X)) t‖^2) ≤ 64 := by
  have h := traceF_mass
  rw [transform_mass traceF_l1 traceF_l2] at h
  rw [transform_mass (cut_l1 X) (cut_l2 X)]
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm traceF_l1.aestronglyMeasurable).mp traceF_l2) ?_) h
  filter_upwards with x
  rw [cut_line]
  simp only [indicator]
  split <;> simp

theorem mass_difference {X : ℕ} (hX : 1 ≤ X) :
    (∫ t : ℝ, ‖𝓕 (line traceF) t - 𝓕 (line (cut X)) t‖^2) ≤ 64 / X := by
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have he := (integrableOn_exp_Iic (-log X)).integrable_indicator measurableSet_Iic
  simp_rw [← Pi.sub_apply,← fourier_diff traceF_l1 (cut_l1 X)]
  rw [transform_mass (traceF_l1.sub (cut_l1 X)) (traceF_l2.sub (cut_l2 X))]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (he.const_mul 64) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Pi.sub_apply,cut_line]
    by_cases hx : Real.exp (-x) ≤ X
    · rw [indicator_of_mem (show x ∈ {x : ℝ | exp (-x) ≤ X} from hx),sub_self,norm_zero]
      simp only [indicator,mem_Iic]
      split <;> norm_num <;> positivity
    have h : x ≤ -log X := by
      have := (Real.log_lt_iff_lt_exp hp).mpr (lt_of_not_ge hx)
      linarith
    dsimp only
    rw [indicator_of_notMem (show x ∉ {x : ℝ | exp (-x) ≤ X} from hx),sub_zero,
      indicator_of_mem (show x ∈ Iic (-log X) from h)]
    exact traceF_pt x
  rw [integral_const_mul,integral_indicator measurableSet_Iic,integral_exp_Iic,
    Real.exp_neg,Real.exp_log hp,div_eq_mul_inv]

end
end Erdos137.Trace
#print axioms Erdos137.Trace.mass_difference
#print axioms Erdos137.Trace.cut_mass
