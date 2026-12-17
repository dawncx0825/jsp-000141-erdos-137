import PriceCutDet
namespace Erdos137.Price
open NumberField Finset
open scoped Classical
noncomputable section

variable {K α β γ J : Type} [Field K] [NumberField K] [Fintype α] [Fintype γ]

theorem clear_finite (a : α → K) :
    ∃ (y : 𝓞 K) (x : α → 𝓞 K), (y:K) ≠ 0 ∧ ∀ i, (x i:K) = (y:K) * a i := by
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ ℚ K
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image a)
  have he (i : α) : IsIntegral ℤ ((d:K)*a i) := by
    rw [← zsmul_eq_mul]
    exact h _ (mem_image_of_mem a (mem_univ i))
  refine ⟨d,fun i => ⟨_,he i⟩,?_,fun i => ?_⟩
  · simpa using (show (d:K) ≠ 0 by exact_mod_cast hd)
  · simp; rfl

theorem clear_graph (R : α → β → K) (L : α → β → 𝓞 K) (z : α → 𝓞 K)
    (x : J → α → K) (w : J → γ → K) (Z : J → β → 𝓞 K) (B : γ → β → 𝓞 K)
    (hz : ∀ i, (z i:K) ≠ 0) (hl : ∀ i k, (L i k:K) = (z i:K) * R i k)
    (he : ∀ j k, ∑ i, x j i * R i k = (Z j k:K) + ∑ i, w j i * (B i k:K)) :
    ∃ (y : J → 𝓞 K) (c : J → α → 𝓞 K) (u : J → γ → 𝓞 K),
      (∀ j, (y j:K) ≠ 0) ∧ (∀ j i, (c j i:K) * z i = (y j:K) * x j i) ∧
      (∀ j i, u j i ≠ 0 → w j i ≠ 0) ∧
      ∀ j k, ∑ i, c j i * L i k = y j * Z j k + ∑ i, u j i * B i k := by
  choose y a hy ha using fun j => clear_finite (Sum.elim (fun i => x j i / z i) (w j))
  let c := fun j i => a j (.inl i)
  let u := fun j i => a j (.inr i)
  have hc (j i) : (c j i:K) * z i = (y j:K) * x j i := by
    rw [show (c j i:K) = (y j:K)*(x j i / z i) from ha j (.inl i),mul_assoc,
      div_mul_cancel₀ _ (hz i)]
  have hu (j i) : (u j i:K) = (y j:K) * w j i := ha j (.inr i)
  refine ⟨y,c,u,hy,hc,?_,?_⟩
  · intro j i h hw
    exact h (Subtype.ext ((hu j i).trans (by rw [hw,mul_zero]; rfl)))
  · intro j k
    apply (show Function.Injective (algebraMap (𝓞 K) K) from fun _ _ h => Subtype.ext h)
    rw [map_sum,map_add,map_mul,map_sum]
    simp only [map_mul]
    change (∑ i, (c j i:K) * (L i k:K)) = (y j:K) * Z j k + ∑ i, (u j i:K)*(B i k:K)
    simp only [hl,← mul_assoc,hc,hu]
    simp only [mul_assoc,← mul_sum,he,mul_add]

end
end Erdos137.Price
#print axioms Erdos137.Price.clear_graph
