import UpSignals
import UpBatchFee

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative Erdos137.Relative.Joint Calendar Filter Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)


attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

namespace Signals
variable {G : ℕ} (B : Signals I E X Z G)

def widths (m : ℕ) :=
  (∀ j i l, (G:ℝ) ≤ B.Y j i l) ∧
  (∀ j i l, log (B.Y j i l) = offset hζ V fee D (B.W j) (B.old j) i l) ∧
  (∀ j i l, log (B.Y j i l) ≤ (G:ℝ)^m)

def widthMean := 𝔼 j, B.W j
def pastMean (l : Parts X Z) := 𝔼 j, B.old j l

theorem average_fee (ht : 1 ≤ t) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (B : Signals I E X Z G), B.widths hζ V fee D m →
      ∀ (k : ℕ) (cmd : Fin (k+1) → B.Commands),
        (∀ i, B.κ*(cmd i).rest.fee ≤ δ/4*B.scale) →
        (𝔼 i, (B.read hζ V U fee D A (cmd i)).fee) ≤
          allMarkers hζ t V fee D B.widthMean B.pastMean + δ := by
  filter_upwards [batch_fee hζ V U fee D A ht hd m] with G h
  intro B hB k cmd he
  refine expect_le univ_nonempty fun i _ => ?_
  exact h B.hk B.pos B.C B.H B.nonneg (cmd i).rest B.W B.old
    hB.1 hB.2.1 hB.2.2 B.dev B.rms (he i)

end Signals
end
end Erdos137.Up
#print axioms Erdos137.Up.Signals.average_fee
