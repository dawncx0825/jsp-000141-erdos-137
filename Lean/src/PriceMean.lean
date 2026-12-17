import PriceDifferent

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative Erdos364.Stability
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.ABC
open scoped Classical ArithmeticFunction
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)

def support (E : Type) [Field E] [NumberField E] (M : ℕ) (a X : ℝ) :=
  ramSet E M ∪ (nset a X).biUnion fun n => above E n.minFac

def costSet (E : Type) [Field E] [NumberField E] (M : ℕ) (a X : ℝ) :=
  (support E M a X).image Relative.place

def atPlace (a X : ℝ) (S : Actual E) (v : FinitePlace E) :=
  (∑ n ∈ nset a X, if v ∈ above E n.minFac then Λ n * localEdge a X S S n v else 0)
    + localSame hζ a X S v

def meanAt (X m : ℕ) (v : FinPlace E) := atPlace hζ 1 X (traceRow m) v.mathlib

theorem same_zero (a X : ℝ) (S : Actual E) (v : FinitePlace E) (hv : v ∉ ramSet E M) :
    localSame hζ a X S v = 0 := by
  have h := localDiag_split hζ a X S v
  rw [localDiag_zero hζ _ _ _ _ _ hv,delta_zero hζ v hv] at h
  linarith

theorem place_zero (a X : ℝ) (S : Actual E) (v : FinitePlace E) (hv : v ∉ support E M a X) :
    atPlace hζ a X S v = 0 := by
  rw [atPlace,same_zero hζ a X S v (fun h => hv (mem_union_left _ h)),add_zero]
  exact sum_eq_zero fun n hn => ite_eq_right fun h => hv (mem_union_right _
    (mem_biUnion.mpr ⟨n,hn,h⟩))

theorem place_sum (a X : ℝ) (S : Actual E) :
    (∑ v ∈ support E M a X, measure v * atPlace hζ a X S v) = (packet hζ a X S).C := by
  simp only [packet,atPlace,mul_add,sum_add_distrib,mul_sum]
  congr 1
  · rw [sum_comm,galDirected]
    refine sum_congr rfl fun n hn => ?_
    have hf : (support E M a X).filter (fun v => v ∈ above E n.minFac) = above E n.minFac := by
      ext v
      exact mem_filter.trans (and_iff_right_of_imp fun hv => mem_union_right _ (mem_biUnion.mpr ⟨n,hn,hv⟩))
    simp only [mul_ite,mul_zero,← sum_filter,hf,galEdge,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · symm
    exact sum_subset subset_union_left fun v _ hv => by rw [same_zero hζ a X S v hv,mul_zero]

theorem packet_sum (a X : ℝ) (S : Actual E) (s : Finset (FinPlace E)) (hs : costSet E M a X ⊆ s) :
    (∑ v ∈ s, v.place.weight * atPlace hζ a X S v.mathlib) = (packet hζ a X S).C := by
  rw [← sum_subset hs (fun v _ hv => show v.place.weight * atPlace hζ a X S v.mathlib = 0 from
    mul_eq_zero_of_right _ (place_zero hζ a X S _ fun h => hv (mem_image.mpr
      ⟨_,h,FinitePlace.equivHeightOneSpectrum.apply_symm_apply v⟩)))]
  rw [costSet,sum_image ((show Function.Injective (Relative.place (E:=E)) from FinitePlace.equivHeightOneSpectrum.injective).injOn),← place_sum hζ a X S]
  exact sum_congr rfl fun v _ => by rw [place_mathlib]; rfl

include hm hg hu in
theorem mean_sum {X : ℕ} (hx : 1 ≤ X) (m : ℕ) (s : Finset (FinPlace E))
    (hs : costSet E M 1 X ⊆ s) :
    (∑ v ∈ s, v.place.weight * meanAt hζ X m v) =
      Fintype.card Gal(E/ℚ) * (m^2 * (Trace.profile X).C +
        logRootDiscriminant E / 2 * (m^2 * (Trace.profile X).Q)) := by
  rw [← different_total hζ hm hg hu,← trace_packet hζ hx m]
  exact packet_sum hζ 1 X (traceRow m) s hs

end
end Erdos137.Price
#print axioms Erdos137.Price.mean_sum
#print axioms Erdos137.Price.packet_sum
