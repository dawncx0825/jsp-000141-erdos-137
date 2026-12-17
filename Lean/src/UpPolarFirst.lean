import UpTensorRank
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
open Finset Submodule Module NumberField
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (T : (Fin n → K) ≃ₗ[K] (Fin n → K))
  (A : Fin n → Fin n → 𝓞 K)
  (hT : ∀ i, T (Pi.single i (1:K)) = liftRows (algebraMap (𝓞 K) K) (A i))
  (S : Set (Fin n → 𝓞 K))

def later (i : Fin n) := A '' {j | i < j}

include hT in
theorem tail_image (i : Fin n) (x : Fin n → K) (hx : ∀ j ≤ i, x j = 0) :
    T x ∈ fieldSpan (later A i) := by
  have he : x = ∑ j, x j • (Pi.single j (1:K) : Fin n → K) := by
    funext k
    rw [Finset.sum_apply,sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
    simp
  rw [he,map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul,hT]
  rcases le_or_gt j i with h|h
  · simp [hx j h]
  exact Submodule.smul_mem _ _ (subset_span ⟨_,⟨j,h,rfl⟩,rfl⟩)

include hT in
theorem first_span (i : Fin n) (k : ℕ)
    (had : admits (coefficient T S ⊔ headSpace K n k) i) :
    liftRows (algebraMap (𝓞 K) K) (A i) ∈
      fieldSpan ((S ∪ initial A k) ∪ later A i) := by
  obtain ⟨x,hx,h₁,h₂⟩ := had
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
  have hs : T x ∈ fieldSpan (S ∪ initial A k) := by
    have hm : T v ∈ fieldSpan (initial A k) := by
      rw [← image_head T A hT]
      exact ⟨v,hv,rfl⟩
    rw [← he,map_add,fieldSpan,Set.image_union,span_union]
    exact Submodule.add_mem_sup hu hm
  have ht : T (Pi.single i 1 - x) ∈ fieldSpan (later A i) := by
    refine tail_image T A hT i _ fun j hj => ?_
    rcases hj.eq_or_lt with rfl|h
    · simp [h₁]
    simp [Pi.single_eq_of_ne h.ne,h₂ j h]
  rw [fieldSpan,Set.image_union,span_union,← hT]
  simpa only [map_sub,add_sub_cancel,fieldSpan] using Submodule.add_mem_sup hs ht

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.first_span
