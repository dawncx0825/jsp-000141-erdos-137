import UpFinite
import PriceMean
import GeomConcrete
import ContactReady

namespace Erdos137.Relative
open NumberField Real Finset Module Erdos364.Relative OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

variable {K : Type} [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {Y : ℕ} (hy : 1 ≤ Y)

include hF hm hg hu hy in
theorem mixed_mean (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
    (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)
    (extra : Finset (FinPlace E)) :
    ∃ (z : Fin 2 → 𝓞 E) (D : ∀ p, LocalPair F E p)
      (X : ∀ v, Selected v (D v.resPrime) z (mixedFlag n r hr q i v))
      (T : Finset (FinPlace E)), (z 0:E) ≠ 0 ∧ (z 1:E) = (z 0:E)*q ∧
      extra ⊆ T ∧ baseSupport E n ⊆ T ∧ Price.costSet E M 1 Y ⊆ T ∧ ∀ S : Finset (FinPlace E), T ⊆ S →
      finrank F E * (pivotSum E n + deltaMass E) ≤
        (∑ v ∈ S, v.place.weight * (X v).pivot) ∧
      (∑ v ∈ S, v.place.weight * (D v.resPrime).cut (emb v 1)) ≤
        finrank F E * (contactSum E n + deltaMass E) ∧
      ∀ m, (Scalar.index m * (finrank F E * (pivotSum E n + deltaMass E) -
          finrank F E * (contactSum E n + deltaMass E)/2) ≤
        ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
          (X v).rate m t (scaleW n v.resPrime/t))) ∧
        (∑ v ∈ S, v.place.weight * Price.meanAt hζ Y m v) =
          2 * finrank F E * (m^2 * (Trace.profile Y).C +
            OAI.NumberTheory.ABC.logRootDiscriminant E / 2 * (m^2 * (Trace.profile Y).Q)) := by
  obtain ⟨z,D,X,T,hz,hq,he,ht,h⟩ := mixed_finite hr hF n q i hf (extra ∪ Price.costSet E M 1 Y)
  have hs1 : extra ⊆ T := subset_union_left.trans he
  have hs2 : Price.costSet E M 1 Y ⊆ T := subset_union_right.trans he
  refine ⟨z,D,X,T,hz,hq,hs1,ht,hs2,fun S hs => ?_⟩
  obtain ⟨hp,hc,hv⟩ := h S hs
  refine ⟨hp,hc,fun m => ⟨hv m,?_⟩⟩
  rw [Price.mean_sum hζ hm hg hu hy m S (hs2.trans hs)]
  have hcard : Fintype.card Gal(E/ℚ) = 2 * finrank F E := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
      ← finrank_mul_finrank ℚ F E,hF]
  rw [hcard,Nat.cast_mul,Nat.cast_ofNat]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.mixed_mean

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar
open OAI.NumberTheory.Transcendence.Arith Real Module
open scoped Classical
noncomputable section
variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  {r : 𝓞 F} (hr : r^2 = 3) (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)


variable [IsGalois ℚ E] [IsGalois ℚ L] {M : ℕ} [NeZero M] {ζ : L}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin E ({ζ} : Set L) = ⊤) (hu : Up.good E M)
  {Y : ℕ} (hy : 1 ≤ Y)

include hm hg hu hy hf in
theorem mixed_mean (hF : finrank ℚ F = 2) (extra : Finset (FinPlace L)) :
    let j := algebraMap E L
    let flags := mixedFlag n r hr (j q) (i ∘ belowPlace j)
    ∃ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z (flags v))
      (T : Finset (FinPlace L)), (z 0:L) ≠ 0 ∧ (z 1:L) = (z 0:L)*j q ∧
      extra ⊆ T ∧ baseSupport L n ⊆ T ∧ Price.costSet L M 1 Y ⊆ T ∧ ∀ S : Finset (FinPlace L), T ⊆ S →
      ∀ m, (index m * (finrank F L * (pivotSum L n + deltaMass L) -
          finrank F L * (contactSum L n + deltaMass L)/2) ≤
        ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
          (X v).rate m t (scaleW n v.resPrime/t))) ∧
        (∑ v ∈ S, v.place.weight * Price.meanAt hζ Y m v) =
          2 * finrank F L * (m^2 * (Trace.profile Y).C +
            OAI.NumberTheory.ABC.logRootDiscriminant L / 2 * (m^2 * (Trace.profile Y).Q)) := by
  intro j flags
  obtain ⟨z,D,X,T,hz,hq,he,ht,h⟩ := local_inequality hr n q i hf hF (extra ∪ Price.costSet L M 1 Y)
  have hs1 : extra ⊆ T := Finset.subset_union_left.trans he
  have hs2 : Price.costSet L M 1 Y ⊆ T := Finset.subset_union_right.trans he
  refine ⟨z,D,X,T,hz,hq,hs1,ht,hs2,fun S hs m => ⟨h S hs m,?_⟩⟩
  rw [Price.mean_sum hζ hm hg hu hy m S (hs2.trans hs)]
  have hcard : Fintype.card Gal(L/ℚ) = 2 * finrank F L := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
      ← finrank_mul_finrank ℚ F L,hF]
  rw [hcard,Nat.cast_mul,Nat.cast_ofNat]

end
end Erdos137.Up
#print axioms Erdos137.Up.mixed_mean
