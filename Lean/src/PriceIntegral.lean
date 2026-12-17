import PriceRate

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith Real Module Finset MeasureTheory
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

def levelsFor (Y : ℕ) (T : ℝ) (p : Nat.Primes) :=
  max 3 (max (Nat.log p.val Y) (Nat.log p.val ⌊T⌋₊))

theorem levelsFor_mean (Y : ℕ) (T : ℝ) (p : Nat.Primes) :
    Nat.log p.val ⌊(Y:ℝ)⌋₊ ≤ levelsFor Y T p := by
  rw [Nat.floor_natCast]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem levelsFor_rows (Y : ℕ) (T : ℝ) (p : Nat.Primes) :
    Nat.log p.val ⌊T⌋₊ ≤ levelsFor Y T p :=
  (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 900000 in
include hm hg hu hy hf in
theorem real_integral (hF : finrank ℚ F = 2) (extra : Finset (FinPlace L))
    (he : ∀ v : FinPlace L, Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1
      (excess hζ V U T v (levelsFor Y T v.resPrime)) (excessAt hζ V U T v)) :
    let j := algebraMap E L
    let flags := mixedFlag n r hr (j q) (i ∘ belowPlace j)
    ∃ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z (flags v))
      (B : Finset (FinPlace L)), (z 0:L) ≠ 0 ∧ (z 1:L) = (z 0:L)*j q ∧
      extra ⊆ B ∧ baseSupport L n ⊆ B ∧ costSet L M 1 Y ⊆ B ∧ costSet L M 1 T ⊆ B ∧
      ∀ m, (∀ v : FinPlace L, IntervalIntegrable
        ((X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime)) MeasureTheory.volume (1/(v.resPrime.val:ℝ)) 1) ∧
      ∀ S : Finset (FinPlace L), B ⊆ S →
        index m * (finrank F L * (pivotSum L n + deltaMass L) -
          finrank F L * (contactSum L n + deltaMass L)/2) +
        ((m:ℝ)+1)*(2 * finrank F L * (m^2 * (Trace.profile Y).C +
            OAI.NumberTheory.ABC.logRootDiscriminant L / 2 * (m^2 * (Trace.profile Y).Q))) +
        ((∑ a, (packet hζ 1 T (U a)).C) - ∑ a, (packet hζ 1 T (V a)).C) ≤
          ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
            (X v).realRate hζ V U Y T m (levelsFor Y T v.resPrime) t) := by
  intro j flags
  obtain ⟨z,D,X,B,hz,hq,hb,hf',hy',hh⟩ :=
    mixed_mean hr n q i hf hζ hm hg hu hy hF (extra ∪ costSet L M 1 T)
  have ht' : costSet L M 1 T ⊆ B := subset_union_right.trans hb
  refine ⟨z,D,X,B,hz,hq,subset_union_left.trans hb,hf',hy',ht',fun m => ?_⟩
  have ev (v : FinPlace L) := (X v).realRate_eval hζ hm hg hu V U m (levelsFor Y T v.resPrime)
    (by exact_mod_cast hy : 1 ≤ (Y:ℝ)) (levelsFor_mean _ _ _) (he v)
  refine ⟨fun v => (ev v).int,fun S hs => ?_⟩
  obtain ⟨h1,h2⟩ := hh S hs m
  rw [← h2,← excess_sum hζ V U S (ht'.trans hs)]
  refine le_trans (add_le_add (add_le_add h1 le_rfl) le_rfl) ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun v _ => ?_)
  rw [(ev v).val,meanAt,mul_add,mul_add,
    show (mixedFlag n r hr ((algebraMap E L) q) (i ∘ belowPlace (algebraMap E L)) v).w =
      scaleW n v.resPrime by rfl]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.real_integral
