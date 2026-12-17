import PriceDelta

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
theorem row_integral (hF : finrank ℚ F = 2) (s : Finset (FinitePlace E))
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
        index m * (finrank F L * (pivotSum L n + deltaMass L) -
          finrank F L * (contactSum L n + deltaMass L)/2) +
        ((m:ℝ)+1)*(2 * finrank F L * (m^2 * (Trace.profile Y).C +
            OAI.NumberTheory.ABC.logRootDiscriminant L / 2 * (m^2 * (Trace.profile Y).Q))) +
        ((∑ a, (packet hζ 1 T (U a)).C) - ∑ a, (packet hζ 1 T (V a)).C) +
        index m * finrank F L * ((79/50) * (∑ v ∈ s, delta v 1 q / degree E)) ≤
          ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
            (X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime) t +
              index m * finrank F L * rowRate v (j q) t) := by
  intro j flags
  obtain ⟨z,D,X,B,hz,hq,hb,hb',hy',ht',hh⟩ :=
    real_integral hr n q i hf hζ hm hg hu hy V U T hF (extra ∪ rowSupport j s) he
  have hr' : rowSupport j s ⊆ B := subset_union_right.trans hb
  refine ⟨z,D,X,B,hz,hq,subset_union_left.trans hb,hr',hb',hy',ht',fun m => ?_⟩
  obtain ⟨hint,hbase⟩ := hh m
  have ev (v : FinPlace L) := (row_eval v (j q)).mul (index m * finrank F L)
  refine ⟨fun v => (hint v).add (ev v).int,fun S hs => ?_⟩
  refine le_trans (add_le_add (hbase S hs) le_rfl) (le_of_eq ?_)
  rw [← row_sum j q s h S (hr'.trans hs),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [intervalIntegral.integral_add (hint v) (ev v).int,(ev v).val]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.row_integral
