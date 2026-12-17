import PriceTrace

namespace Erdos137.Up
open Erdos137.Price Finset NumberField
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem conjugation_eq (φ : E →+* ℂ) :
    conjAt (InfinitePlace.mk φ).embedding = conjAt φ := by
  rcases InfinitePlace.embedding_mk_eq φ with h|h
  · rw [h]
  rw [h]
  refine (conjAt_spec _).ext ?_
  apply RingHom.ext
  intro x
  change star (star (φ x)) = star (φ (conjAt φ x))
  rw [(conjAt_spec φ).eq]

theorem weighted_arch (a t : ℝ) (S T : Actual E) :
    meanArch a t S T =
    (∑ v : InfinitePlace E, (v.mult:ℝ) * galArch (conjAt v.embedding) a t S T) /
      Module.finrank ℚ E := by
  rw [meanArch,expect_eq_sum_div_card,card_univ,Embeddings.card,
    ← sum_fiberwise univ (@InfinitePlace.mk E _)]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun φ hφ => ?_
  rw [← (mem_filter.mp hφ).2,conjugation_eq]

def rowArch (c : Gal(E/ℚ)) (t : ℝ) (S T : Actual E) :=
  (galArch c 1 t S S - galArch c 1 t T T)/2

theorem aggregate_arch {I : Type} [Fintype I] (t : ℝ) (S T : I → Actual E) :
    (∑ i, meanArch 1 t (S i) (S i)/2) - (∑ i, meanArch 1 t (T i) (T i)/2) =
    (∑ v : InfinitePlace E, (v.mult:ℝ) * ∑ i, rowArch (conjAt v.embedding) t (S i) (T i)) /
      Module.finrank ℚ E := by
  simp only [weighted_arch,← sum_div]
  rw [← sub_div,← sub_div,← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  simp only [sum_div,rowArch,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.aggregate_arch
