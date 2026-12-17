import PriceRowIntegral
import UpFrameData
import UpNetVolume
import UpSeries

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar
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
  {Y Z : ℕ} (hy : 9 ≤ Y)
  {I : Type} [Fintype I] [DecidableEq I] (V U : I → Price.Actual L) (T : ℝ)
  (fee : I → ℝ) (leaves : ∀ i, LeafData hζ T Y Z (V i) (fee i))
  (m : ℕ) (rows : ℕ → I → Frame.Coordinates m I → L) (det : ℕ → ℝ)
open Filter

def localTotal (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
    (X : ∀ v, Selected v (D v.resPrime) z
      (mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v))
    (S : Finset (FinPlace L)) :=
  ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
    (X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime) t +
      index m * finrank F L * rowRate v (algebraMap E L q) t)

set_option maxHeartbeats 1200000 in
include hm hg hu hy hf in
theorem ordered_of_local (hF : finrank ℚ F = 2) (s : Finset (FinitePlace E))
    (h : ∀ v : FinitePlace E, v ∉ s → v q ≤ 1) (ht : (Y:ℝ) < T)
    (he : ∀ v : FinPlace L, Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1
      (Price.excess hζ V U T v (levelsFor Y T v.resPrime)) (Price.excessAt hζ V U T v))
    (hrank : (∑ i, (Price.packet hζ 1 T (V i)).R) =
      degree L*(m+1)*m*(Trace.profile Y).R + ∑ i, (Price.packet hζ 1 T (U i)).R)
    (htest : ∀ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z
        (mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v)),
      (z 0:L) ≠ 0 → (z 1:L) = (z 0:L)*algebraMap E L q →
      ∀ B : Finset (FinPlace L), rowSupport (algebraMap E L) s ⊆ B →
      baseSupport L n ⊆ B → Price.costSet L M 1 Y ⊆ B → Price.costSet L M 1 T ⊆ B →
      ∀ᶠ l in atTop, ∃ S : Finset (FinPlace L), B ⊆ S ∧
        experiment hζ V U fee leaves m n (algebraMap F L (r:F)) (rows l) (det l)
          (localTotal hr n q i hζ (Y:=Y) V U T m z D X S)) :
    ∀ᶠ l in atTop, Frame.orderedTest n (algebraMap F L (r:F)) Y m
      (fun i => Price.packet hζ 1 T (V i)) (fun i => Price.packet hζ 1 T (U i))
      fee (volumeTarget Y m (finrank F L) (pivotSum L n) (contactSum L n)
        (OAI.NumberTheory.ABC.logRootDiscriminant L) (∑ v ∈ s, delta v 1 q / degree E))
      (det l) (rows l) := by
  have hy' : 1 ≤ Y := by omega
  obtain ⟨z,D,X,B,hz,hq,_,hs,hb,hY,hT,hm'⟩ :=
    net_volume hr n q i hf hζ hm hg hu hy' V U T hF s h ∅ he
  filter_upwards [htest z D X hz hq B hs hb hY hT] with l hl
  obtain ⟨S,hS,hrun⟩ := hl
  exact run_experiment hζ V U fee leaves m n _ _ _ _
    (lt_of_le_of_lt (by exact_mod_cast hy') ht) hrank _ ((hm' m).2 S hS) hrun

end
end Erdos137.Up
#print axioms Erdos137.Up.ordered_of_local
