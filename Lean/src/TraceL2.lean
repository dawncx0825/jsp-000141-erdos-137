import TraceStrip
import TraceParseval

/- The exponential change of variable is adapted from mathlib's
Analysis/MellinInversion.lean, Copyright (c) 2024 Lawrence Wu, Apache 2.0. -/
namespace Erdos137.Trace
open Real Complex Set MeasureTheory FourierTransform
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem rexp_neg_deriv_aux :
    ∀ x ∈ univ, HasDerivWithinAt (rexp ∘ Neg.neg) (-rexp (-x)) univ x :=
  fun x _ ↦ mul_neg_one (rexp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

private theorem rexp_neg_image_aux : rexp ∘ Neg.neg '' univ = Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem rexp_neg_injOn_aux : univ.InjOn (rexp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)

private theorem rexp_cexp_aux (x : ℝ) (s : ℂ) (f : E) :
    rexp (-x) • cexp (-↑x) ^ (s - 1) • f = cexp (-s * ↑x) • f := by
  change (rexp (-x) : ℂ) • _ = _ • f
  rw [← smul_assoc, smul_eq_mul]
  push_cast
  conv in cexp _ * _ => lhs; rw [← cpow_one (cexp _)]
  rw [← cpow_add _ _ (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [pi_pos]) (by simpa using pi_nonneg)]
  ring_nf

def line (f : ℝ → ℂ) (x : ℝ) := Real.exp (x/2) • f (Real.exp (-x))

theorem lineIntegrable {f : ℝ → ℂ} (hf : MellinConvergent f (-(1/2:ℂ))) :
    Integrable (line f) := by
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E} (σ : ℝ) (hh : MellinConvergent g (σ:ℂ)) :
      Integrable (fun x : ℝ => cexp (-↑σ * ↑x) • g (rexp (-x))) := by
    rw [MellinConvergent, ← rexp_neg_image_aux, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ rexp_neg_deriv_aux rexp_neg_injOn_aux] at hh
    simpa [rexp_cexp_aux] using hh
  have hv := aux (g:=f) (-(1/2:ℝ)) (by push_cast; exact hf)
  push_cast at hv
  convert hv using 1
  funext x
  rw [line,← Complex.coe_smul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,
    neg_neg,one_div,div_eq_inv_mul]

lemma carry_sqrt {u : ℝ} (hu : 0 < u) : ‖traceF u‖ ≤ 8 * √u := by
  by_cases h : u < 1
  · rw [zeroF h,norm_zero]; positivity
  rw [traceF_eq,Complex.norm_natCast]
  have : (1:ℝ) ≤ √u := by simpa using Real.sqrt_le_sqrt (le_of_not_gt h)
  linarith [show (carry u:ℝ) ≤ 8 by exact_mod_cast carryBound u]

lemma loss_sqrt {u : ℝ} (hu : 0 < u) : ‖loss u‖ ≤ 100000 * √u := by
  rw [loss,Complex.norm_real,Real.norm_eq_abs]
  have h9 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
  have h9' := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 9)
  by_cases h : u < 1
  · rw [centeredZero h,abs_mul,abs_neg,abs_of_nonneg h9',abs_of_pos hu]
    have hl : u ≤ √u := by nlinarith [Real.sq_sqrt hu.le,Real.sqrt_nonneg u]
    nlinarith [Real.sqrt_nonneg u]
  have hs : (1:ℝ) ≤ √u := by simpa using Real.sqrt_le_sqrt (le_of_not_gt h)
  by_cases ht : 9 ≤ u
  · have he : Real.log u = 2*Real.log (√u) := by rw [Real.log_sqrt hu.le]; ring
    linarith [centeredBound ht,Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)]
  have h0 : ⌊u/9⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hl : ⌊u⌋₊ ≤ 8 := by
    have : ⌊u⌋₊ < 9 := (Nat.floor_lt hu.le).mpr (by norm_num; linarith)
    omega
  have hf : (⌊u⌋₊.factorial:ℝ) ≤ 40320 := by
    exact_mod_cast (show ⌊u⌋₊.factorial ≤ (8:ℕ).factorial from Nat.factorial_le hl)
  have hlg := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ⌊u⌋₊.factorial by exact_mod_cast Nat.factorial_pos _)
  unfold centered
  rw [h0,Nat.factorial_zero,Nat.cast_one,Real.log_one,mul_zero,sub_zero,abs_le]
  constructor <;> nlinarith [Real.log_natCast_nonneg ⌊u⌋₊.factorial]

theorem lineLp {f : ℝ → ℂ} (hi : Integrable (line f)) (C : ℝ)
    (h : ∀ {u}, 0 < u → ‖f u‖ ≤ C * √u) : MemLp (line f) 2 := by
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul C).mono' (by simp only [sq]; exact hi.norm.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [line,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h (Real.exp_pos _)) (Real.exp_pos _).le).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.exp_mul,mul_left_comm,← Real.exp_add,
    show x/2 + -x*(1/2) = 0 by ring, Real.exp_zero,mul_one]

lemma traceF_l1 : Integrable (line traceF) :=
  lineIntegrable (traceF_strip (s:=1/2) (by norm_num) (by norm_num)).1

lemma loss_l1 : Integrable (line loss) :=
  lineIntegrable (loss_strip (s:=1/2) (by norm_num) (by norm_num)).1

theorem traceF_l2 : MemLp (line traceF) 2 := lineLp traceF_l1 8 carry_sqrt
theorem loss_l2 : MemLp (line loss) 2 := lineLp loss_l1 100000 loss_sqrt

end
end Erdos137.Trace
#print axioms Erdos137.Trace.traceF_l2
#print axioms Erdos137.Trace.loss_l2
