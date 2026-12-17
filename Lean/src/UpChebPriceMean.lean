import PriceWarmSum
import UpChebRealObserved
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  {I : Type} [Fintype I] {t : ℝ} (V : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
open Erdos137.Relative Erdos137.Taps.Panel
variable {J : Type} [Fintype J] [Nonempty J]

set_option maxHeartbeats 1600000 in
theorem paid_mean (s : J → ℕ) [∀ j, NeZero (s j)] (T T' : Finset (FinPlace E))
    (hT : Disjoint T T') (ht : costSet E M 1 t ⊆ T)
    (hs : ∀ j, ∀ v : FinPlace E, v ∉ T → v.abv (s j) = 1)
    (old : Parts X Z → ℝ) (value det : FinPlace E → ℝ)
    (pg cg : J → FinPlace E → ℝ) (W : WindowPrice.System E) (R : J → Reading E)
    (rate₀ det₀ flags ε η ξ : ℝ)
    (hv : rate₀ ≤ ∑ v ∈ T, v.place.weight * value v)
    (hd : det₀ = ∑ v ∈ T, v.place.weight * det v)
    (hp : ∀ j, ∀ v ∈ T, priorRate hζ v V fee D +
      (∑ i, (packet hζ 1 t (V i)).R) * (multAt (s j) v * log v.resPrime.val)
        + (value v - det v - ε) - η - pg j v - cg j v ≤
          ((R j).cold W - (R j).warm W v)/(R j).scale)
    (hpg : (𝔼 j, ∑ v ∈ T, v.place.weight * pg j v) ≤ ξ)
    (hcg : (𝔼 j, ∑ v ∈ T, v.place.weight * cg j v) ≤ flags + ξ)
    (ho : oldRate hζ V fee D old - ξ ≤ (𝔼 j, lossOn (R j) W T')) :
    (𝔼 j, (past hζ t V fee D old + log (s j) * ∑ i, (packet hζ 1 t (V i)).R)) +
      rate₀ - flags - det₀ - ((∑ v ∈ T, v.place.weight) * (ε+η) + 3*ξ) ≤
        (𝔼 j, lossOn (R j) W (T ∪ T')) := by
  have h₁ := expect_le_expect (s:=univ) fun j _ => paid_total hζ V fee D (s j) T ht (hs j)
    old value det (pg j) (cg j) (fun v => ((R j).cold W - (R j).warm W v)/(R j).scale)
    rate₀ det₀ ε η hv hd (hp j)
  have h₂ (j) : lossOn (R j) W (T ∪ T') =
      (∑ v ∈ T, v.place.weight * (((R j).cold W - (R j).warm W v)/(R j).scale)) +
      lossOn (R j) W T' := by
    simp only [lossOn,sum_union hT,add_div,← mul_div_assoc,← sum_div]
  simp_rw [h₂]
  simp only [expect_sub_distrib,expect_add_distrib,expect_const univ_nonempty] at h₁ ⊢
  linarith only [h₁,hpg,hcg,ho]
end
end Erdos137.Price
#print axioms Erdos137.Price.paid_mean
