import UpChebPriceChain
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile Erdos137.Taps.Panel
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

open Real
variable [IsGalois ℚ E]
  {M X Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  {I : Type} [Fintype I] {t : ℝ} (V : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (W : WindowPrice.System E) (S : Signals I E X Z G) (R : Fin (k+1) → Reading E)
  (m : ℕ → ℕ) (rate₀ det₀ flags η : ℝ)

structure Bills where
  T : Finset (FinPlace E)
  large : Finset (FinPlace E)
  separate : Disjoint T large
  support : costSet E M 1 t ⊆ T
  ne : ∀ j : Fin (k+1), NeZero (m j)
  units : ∀ j : Fin (k+1), ∀ v : FinPlace E, v ∉ T → v.abv (m j) = 1
  value : FinPlace E → ℝ
  det : FinPlace E → ℝ
  cg : Fin (k+1) → FinPlace E → ℝ
  ε : ℝ
  θ : ℝ
  ξ : ℝ
  reserve : ReserveSteps W k T S.κ S.scale ξ m
  hv : rate₀ ≤ ∑ v ∈ T, v.place.weight * value v
  hd : det₀ = ∑ v ∈ T, v.place.weight * det v
  hp : ∀ j : Fin (k+1), ∀ v ∈ T, priorRate hζ v V fee D +
      (∑ i, (packet hζ 1 t (V i)).R) * (multAt (m j) v * log v.resPrime.val)
        + (value v - det v - ε) - θ - reserve.gap j v - cg j v ≤
          ((R j).cold W - (R j).warm W v)/(R j).scale
  hcg : (𝔼 j, ∑ v ∈ T, v.place.weight * cg j v) ≤ flags + ξ
  old : oldRate hζ V fee D S.pastMean - ξ ≤ (𝔼 j, lossOn (R j) W large)
  small : (∑ v ∈ T, v.place.weight) * (ε+θ) + 3*ξ ≤ η

variable [IsTotallyComplex E] {hζ V fee D W S R m rate₀ det₀ flags η}
set_option maxHeartbeats 1500000 in
theorem Bills.total (B : Bills hζ V fee D W S R m rate₀ det₀ flags η) :
    (𝔼 j : Fin (k+1), (past hζ t V fee D S.pastMean + log (m j) * ∑ i, (packet hζ 1 t (V i)).R)) +
      rate₀ - flags - det₀ - η ≤ (𝔼 j, lossOn (R j) W (B.T ∪ B.large)) := by
  let _ : ∀ j : Fin (k+1), NeZero (m j) := B.ne
  refine (sub_le_sub_left B.small _).trans ?_
  exact paid_mean hζ V fee D (fun j : Fin (k+1) => m j) B.T B.large B.separate B.support
    B.units S.pastMean B.value B.det B.reserve.gap B.cg W R rate₀ det₀ flags B.ε B.θ B.ξ
    B.hv B.hd B.hp (B.reserve.bound S.hk S.scale_pos) B.hcg B.old

end
end Erdos137.Price
#print axioms Erdos137.Price.Bills.total
