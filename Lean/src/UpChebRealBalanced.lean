import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

namespace Erdos137.PrimeSplit
open NumberField Finset OAI.NumberTheory.Transcendence.Arith Real Bornology
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem mixed_size (a : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K a) = Ideal.absNorm (Ideal.span {a}) := by
  rw [Ideal.absNorm_span_singleton,Nat.cast_natAbs,← Rat.cast_intCast,
    Int.cast_abs, Algebra.coe_norm_int, norm_eq_norm]

private theorem scaled_mem {x : mixedSpace K} (hx : x ∈ fundamentalCone K)
    {p : ℝ} (hp : 0 < p) (he : mixedEmbedding.norm x = p) :
    exp (-(log p / Module.finrank ℚ K)) • x ∈ normLeOne K := by
  have hd : (Module.finrank ℚ K:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  refine mem_normLeOne.mpr ⟨smul_mem_of_mem hx (exp_pos _).ne',?_⟩
  rw [mixedEmbedding.norm_smul,abs_of_pos (exp_pos _),← exp_nat_mul,
    mul_neg,mul_div_cancel₀ _ hd,exp_neg,exp_log hp,he,inv_mul_cancel₀ hp.ne']

theorem balanced (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : FinPlace K) (a : 𝓞 K), v.f = 1 →
      Ideal.span {a} = v.asIdeal → ∃ b : 𝓞 K, Ideal.span {b} = v.asIdeal ∧
        ∀ σ : K →+* ℂ, ‖σ b‖ ≤ exp (log v.resPrime.val / Module.finrank ℚ K + C) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro v a hf ha
  have hp : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  have hm : mixedEmbedding.norm (mixedEmbedding K a) = v.resPrime.val := by
    rw [mixed_size,ha,v.absNorm_eq,hf,pow_one]
  obtain ⟨u,hu⟩ := exists_unit_smul_mem (hm.trans_ne hp.ne')
  let b := u.val * a
  have hb : Ideal.span {b} = v.asIdeal := by
    rw [show b = _ from rfl,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.top_mul,ha]
  have hbu : u • mixedEmbedding K a = mixedEmbedding K b :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [hbu] at hu
  have he : mixedEmbedding.norm (mixedEmbedding K b) = v.resPrime.val := by
    rw [mixed_size,hb,v.absNorm_eq,hf,pow_one]
  refine ⟨b,hb,?_⟩
  intro σ
  let w := InfinitePlace.mk σ
  let t := log v.resPrime.val / Module.finrank ℚ K
  have hh := hC _ (scaled_mem hu hp he)
  rw [norm_eq_sup'_normAtPlace] at hh
  have hw := (Finset.sup'_le_iff _ _).mp hh w (mem_univ _)
  rw [normAtPlace_smul,normAtPlace_apply,abs_of_pos (exp_pos _),exp_neg] at hw
  change (exp t)⁻¹ * ‖σ b‖ ≤ C at hw
  rw [inv_mul_le_iff₀ (exp_pos _)] at hw
  rw [exp_add]
  exact hw.trans (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans (by linarith [Real.add_one_le_exp (max C 1)])) (exp_pos t).le)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.balanced
