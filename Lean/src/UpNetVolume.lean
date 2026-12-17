import PriceRowIntegral
import UpFrameData

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith Real Module Finset MeasureTheory
open Erdos364.Stability
open scoped Classical
noncomputable section
variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  {r : 𝓞 F} (hr : r^2 = 3) (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)
  [IsGalois ℚ E] [IsGalois ℚ L] {M : ℕ} [NeZero M] {ζ : L}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin E ({ζ} : Set L) = ⊤) (hu : Up.good E M)
  {Y : ℕ} (hy : 1 ≤ Y)
  {I : Type} [Fintype I] (V U : I → Actual L) (T : ℝ)

set_option maxHeartbeats 900000 in
include hm hg hu hy hf in
theorem net_volume (hF : finrank ℚ F = 2) (s : Finset (FinitePlace E))
    (h : ∀ v : FinitePlace E, v ∉ s → v q ≤ 1) (extra : Finset (FinPlace L))
    (he : ∀ v : FinPlace L, Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1
      (excess hζ V U T v (levelsFor Y T v.resPrime)) (excessAt hζ V U T v)) :
    let j := algebraMap E L
    let flags := mixedFlag n r hr (j q) (i ∘ belowPlace j)
    ∃ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z (flags v))
      (B : Finset (FinPlace L)), (z 0:L) ≠ 0 ∧ (z 1:L) = (z 0:L)*j q ∧
      extra ⊆ B ∧ rowSupport j s ⊆ B ∧ baseSupport L n ⊆ B ∧ costSet L M 1 Y ⊆ B ∧ costSet L M 1 T ⊆ B ∧
      ∀ m, (∀ v : FinPlace L, IntervalIntegrable
        (fun t => (X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime) t +
          index m * finrank F L * rowRate v (j q) t) MeasureTheory.volume (1/(v.resPrime.val:ℝ)) 1) ∧
      ∀ S : Finset (FinPlace L), B ⊆ S →
        volumeTarget Y m (finrank F L) (pivotSum L n) (contactSum L n)
          (OAI.NumberTheory.ABC.logRootDiscriminant L) (∑ v ∈ s, delta v 1 q / degree E) +
          (∑ a, (packet hζ 1 T (U a)).C) - (∑ a, (packet hζ 1 T (V a)).C) ≤
          ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
            (X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime) t +
              index m * finrank F L * rowRate v (j q) t) := by
  intro j flags
  obtain ⟨z,D,X,B,hz,hq,hb,hs,hb',hy',ht',hr⟩ :=
    row_integral hr n q i hf hζ hm hg hu hy V U T hF s h extra he
  refine ⟨z,D,X,B,hz,hq,hb,hs,hb',hy',ht',fun m => ⟨(hr m).1,fun S hS => ?_⟩⟩
  refine le_trans (le_of_eq ?_) ((hr m).2 S hS)
  dsimp only [volumeTarget,deltaMass,orderMass]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.net_volume
