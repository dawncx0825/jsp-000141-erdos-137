import ScalarFramePriorTransition
import ScalarFramePriorOrbit
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {v : FinPlace K} {I : Type} [Fintype I]

theorem full_span (he : v.e = 1) (hf : v.f = 1) (g : I ≃ Gal(K/ℚ)) :
    Ideal.span {(v.resPrime.val : 𝓞 K)} = ∏ i, ((g i)⁻¹ • v).asIdeal := by
  let J := ∏ i, ((g i)⁻¹ • v).asIdeal
  have hl : Ideal.span {(v.resPrime.val : 𝓞 K)} ≤ J := by
    rw [Ideal.span_singleton_le_iff_mem]
    unfold J
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [Submodule.mem_iInf]
      intro i _
      simpa using ((g i)⁻¹ • v).resPrime_mem
    intro i _ j _ hij
    apply Ideal.isCoprime_of_isMaximal
    exact fun h => hij (g.injective (inv_injective (split_orbit he hf h)))
  have hn : Ideal.absNorm J = v.resPrime.val ^ Module.finrank ℚ K := by
    simp [J,map_prod,v.absNorm_eq,hf,Fintype.card_congr g]
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  obtain ⟨D,hD⟩ := Ideal.dvd_iff_le.mpr hl
  have heq := congrArg Ideal.absNorm hD
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_mul, hn] at heq
  have h1 : Ideal.absNorm D = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos v.resPrime.property.pos (Module.finrank ℚ K))
    simpa using heq.symm
  rw [hD,Ideal.absNorm_eq_one_iff.mp h1,Ideal.mul_top]

def fullStep (he : v.e = 1) (hf : v.f = 1) (g : I ≃ Gal(K/ℚ)) : Step v I :=
  selectedStep he hf g g.injective v.resPrime.val (full_span he hf g)

omit [IsGalois ℚ K] in
theorem empty_span [IsEmpty I] (g : I → Gal(K/ℚ)) :
    Ideal.span {(1:𝓞 K)} = ∏ i, ((g i)⁻¹ • v).asIdeal := by simp

def emptyStep (he : v.e = 1) (hf : v.f = 1) [IsEmpty I] : Step v I :=
  selectedStep he hf (fun _ => 1) (fun i => isEmptyElim i) 1 (empty_span _)

open scoped Pointwise in
omit [IsGalois ℚ K] in
theorem conjugate_span {a : 𝓞 K} (ha : Ideal.span {a} = v.asIdeal) (g : Gal(K/ℚ)) :
    Ideal.span {g • a} = (g • v).asIdeal := by
  rw [FinPlace.asIdeal_smul,← ha]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨g⁻¹ • b, by rw [smul_mul',inv_smul_smul]⟩
  · rintro ⟨b,hb⟩
    exact ⟨g • b, by rw [← smul_mul', ← hb,smul_inv_smul]⟩

omit [IsGalois ℚ K] in
theorem partial_span {a : 𝓞 K} (ha : Ideal.span {a} = v.asIdeal) (g : I → Gal(K/ℚ)) :
    Ideal.span {∏ i, (g i)⁻¹ • a} = ∏ i, ((g i)⁻¹ • v).asIdeal := by
  rw [← Ideal.prod_span_singleton]
  exact prod_congr rfl fun i _ => conjugate_span ha _

def partialStep (he : v.e = 1) (hf : v.f = 1) {a : 𝓞 K} (ha : Ideal.span {a} = v.asIdeal)
    (g : I ↪ Gal(K/ℚ)) : Step v I :=
  selectedStep he hf g g.injective _ (partial_span ha g)

end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.fullStep
#print axioms Erdos137.Scalar.Frame.Cold.Prior.partialStep
