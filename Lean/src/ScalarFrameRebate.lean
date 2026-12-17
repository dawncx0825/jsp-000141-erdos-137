import ScalarFrameSpans
import ScalarFrameInvert

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear
open scoped Classical
noncomputable section

variable {E I : Type} {n : ℕ} [Field E] [NumberField E]
  (T : (Fin n → E) ≃ₗ[E] (I → E)) (R : Fin n → I → 𝓞 E)
  (hT : ∀ i, T (Pi.single i (1:E)) = liftRows (algebraMap (𝓞 E) E) (R i))

def initial (k : ℕ) := R '' {i | i.val < k}

def fieldSpan (S : Set (I → 𝓞 E)) :=
  span E (liftRows (algebraMap (𝓞 E) E) '' S)

def coefficient (S : Set (I → 𝓞 E)) :=
  (fieldSpan S).comap T.toLinearMap

include hT in
theorem image_head (k : ℕ) :
    (headSpace E n k).map T.toLinearMap = fieldSpan (initial R k) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have he : x = ∑ i, x i • (Pi.single i (1:E) : Fin n → E) := by
      ext j
      rw [Finset.sum_apply,sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi.symm]
      simp
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    rcases lt_or_ge i.val k with h|h
    · apply Submodule.smul_mem
      exact subset_span ⟨_,⟨i,h,rfl⟩,(hT i).symm⟩
    simp [show x i = 0 from hx i h]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨Pi.single i 1,fun j hj => Pi.single_eq_of_ne
    (show j ≠ i by intro h; subst j; exact (not_le.mpr hi) hj) _,hT i⟩

include hT in
theorem ordered_dim (S : Set (I → 𝓞 E)) (k : ℕ) :
    dim (coefficient T S ⊓ headSpace E n k) =
      (finrank E (↥(fieldSpan S ⊓ fieldSpan (initial R k))):ℝ) := by
  let W := coefficient T S ⊓ headSpace E n k
  have h := LinearMap.finrank_range_of_inj (show Function.Injective
      (T.toLinearMap.domRestrict W) from fun _ _ he => Subtype.ext (T.injective he))
  rw [LinearMap.range_domRestrict] at h
  have he : W.map T.toLinearMap = fieldSpan S ⊓ fieldSpan (initial R k) := by
    rw [← image_head T R hT,inf_comm (fieldSpan S),Submodule.map_inf_eq_map_inf_comap,
      inf_comm (headSpace E n k)]
    rfl
  rw [he] at h
  exact congrArg Nat.cast h.symm

include hT in
theorem row_available (S : Set (I → 𝓞 E)) (i : Fin n) (h : pivot (coefficient T S) i) :
    liftRows (algebraMap (𝓞 E) E) (R i) ∈ fieldSpan (S ∪ initial R i.val) := by
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp ((pivot_iff _ i).mp h)
  rw [← hT,← he,map_add,fieldSpan,Set.image_union,span_union]
  have ht : T y ∈ fieldSpan (initial R i.val) := by
    rw [← image_head T R hT]
    exact ⟨y,hy,rfl⟩
  exact Submodule.mem_sup.mpr ⟨T x,hx,T y,ht,rfl⟩

end
end Erdos137.Scalar.Frame.Polar
