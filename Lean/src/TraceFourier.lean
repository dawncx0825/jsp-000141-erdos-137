import TraceL2

namespace Erdos137.Trace
open MeasureTheory FourierTransform Complex Real
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section

def vertical (t : ℝ) : ℂ := 1/2 - (2 * (π:ℂ) * t) * I

theorem mellinLine (f : ℝ → ℂ) (t : ℝ) :
    mellin f (-vertical t) = 𝓕 (line f) t := by
  have h : (-vertical t).re = -(1/2) := by simp [vertical]
  have k : (-vertical t).im / (2*π) = t := by
    simp [vertical]
  rw [mellin_eq_fourier,h,k,neg_neg]
  unfold line
  simp only [div_eq_inv_mul,mul_one]

lemma conjugate (f : ℝ → ℂ) (hr : ∀ x, conj (f x) = f x) (t : ℝ) :
    𝓕 (line f) (-t) = conj (𝓕 (line f) t) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [line,← Complex.coe_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul,
    ← Complex.exp_conj, map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.conj_ofReal,hr]
  push_cast
  ring_nf

theorem transform_product (t : ℝ) :
    (𝓕 (line loss) t * conj (𝓕 (line traceF) t) +
      𝓕 (line traceF) t * conj (𝓕 (line loss) t))/2 =
    (kernel (vertical t) + kernel (1-vertical t))/2 *
      𝓕 (line traceF) t * conj (𝓕 (line traceF) t) := by
  have h := full_pair (vertical t) (by simp [vertical])
  have ht : 1-vertical t = vertical (-t) := by simp only [vertical,ofReal_neg]; ring
  rw [ht,mellinLine,mellinLine,mellinLine,mellinLine,
    conjugate traceF (by intro x; rw [traceF_eq]; simp),
    conjugate loss (by intro x; exact conj_ofReal _),← ht] at h
  exact h

theorem product_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    Integrable (fun x => 𝓕 g x * conj (𝓕 f x)) := by
  have h := L2.integrable_inner (𝕜:=ℂ) (𝓕 (hf₂.toLp f)) (𝓕 (hg₂.toLp g))
  apply h.congr
  filter_upwards [transform_coe hf hf₂,transform_coe hg hg₂] with t ha hb
  rw [ha,hb,RCLike.inner_apply]

def spectral (t : ℝ) := (kernel (vertical t) + kernel (1-vertical t))/2 *
    𝓕 (line traceF) t * conj (𝓕 (line traceF) t)

theorem spectral_value :
    (∫ t : ℝ, spectral t) = ∫ x : ℝ, line loss x * line traceF x := by
  have h1 := product_integrable traceF_l1 traceF_l2 loss_l1 loss_l2
  have h2 := product_integrable loss_l1 loss_l2 traceF_l1 traceF_l2
  have hm : ∀ x, conj (line traceF x) = line traceF x := by
    intro x
    rw [line,traceF_eq,← coe_smul,smul_eq_mul,map_mul,conj_ofReal]
    simp
  have hn : ∀ x, conj (line loss x) = line loss x := by
    intro x
    rw [line,← coe_smul,smul_eq_mul,map_mul,conj_ofReal]
    simp [loss]
  unfold spectral
  simp_rw [← transform_product]
  rw [integral_div,integral_add h1 h2,plancherel_pair traceF_l1 traceF_l2 loss_l1 loss_l2,
    plancherel_pair loss_l1 loss_l2 traceF_l1 traceF_l2]
  simp_rw [hm,hn,mul_comm (line traceF _)]
  ring

end
end Erdos137.Trace
#print axioms Erdos137.Trace.transform_product
#print axioms Erdos137.Trace.spectral_value
