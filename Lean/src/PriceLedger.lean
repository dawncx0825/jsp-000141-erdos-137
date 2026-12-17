import PriceCombined
import PriceLayerFee

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
open OAI.NumberTheory.Beal.Jets
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))




variable {β : Type} [Fintype β]
set_option maxHeartbeats 700000 in
theorem ledger (l : ℕ) (v : FinPlace E) (D : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (V : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → Price.Actual E)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → ℕ)
    (d₀ : Price.Branch E D → β → ℕ) (k₀ : Price.Branch E D → β → 𝓞 E)
    (B : Band) (H : ℝ) (τ : β → ℝ) :
    (∑ j, accountLayer v V D t a d₀ (fun i => c i) k₀
       (fun j => factorCharge (hu:=hu) P l v j.2 ((v.resPrime.val:ℝ)^j.1.val/a)) B H τ j) =
      (∑ j, rowFee (d₀ j) τ B H) + B.width *
        (scaledDetRate (hu:=hu) P l (action hζ hF) V c v D t a + clearCost v D d₀ k₀) := by
  rw [fee_sum]
  unfold scaledDetRate
  erw [pull_det (hu:=hu) P l v D ha ha']
  have he :
      (∑ j : Price.Branch E D, factorCharge (hu:=hu) P l v j.2 ((v.resPrime.val:ℝ)^j.1.val/a) /
        (v.resPrime.val:ℝ)^j.1.val) =
      ∑ b ∈ range (D+1), (∑ σ, factorCharge (hu:=hu) P l v σ
        ((v.resPrime.val:ℝ)^b/a))/(v.resPrime.val:ℝ)^b := by
    rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
    simp only [sum_div]
  rw [he]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.ledger
