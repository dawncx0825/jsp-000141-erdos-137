import UpChebExperiment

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
  (fee : I → ℝ)
  [IsGalois F E] [IsGalois F L] [IsTotallyComplex L]
  (N : ℕ) (o : Option I → ℕ) (rows : ℕ → I → Frame.Coordinates (2*N) I → L) (det : ℕ → ℝ)
open Filter

def prepareRuns (s : Finset (FinitePlace E)) : Prop :=
  ∀ leaves : ∀ i, LeafData hζ T Y Z (V i) (fee i),
  ∀ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z
        (mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v)),
      (z 0:L) ≠ 0 → (z 1:L) = (z 0:L)*algebraMap E L q →
      ∀ B : Finset (FinPlace L), rowSupport (algebraMap E L) s ⊆ B →
      baseSupport L n ⊆ B → Price.costSet L M 1 Y ⊆ B → Price.costSet L M 1 T ⊆ B →
      ∀ᶠ l in atTop, ∃ S : Finset (FinPlace L), B ⊆ S ∧
        Erdos137.Taps.Panel.configured (a:=n) (q:=q) (i:=i) hr hζ V U fee leaves o z (det l)
          (localTotal hr n q i hζ (Y:=Y) V U T (2*N) z D X S) (rows l)
          (i ∘ belowPlace (algebraMap E L))


variable (hF : finrank ℚ F = 2) (h : StableBase F n q i) (s : Finset (FinitePlace E))

include h in
set_option maxHeartbeats 1500000 in
theorem requests_of_runs (ht : 1 ≤ T) (hY : 9 ≤ Y) (hN : 0 < 2*N)
    (hb : ∀ (leaves : ∀ i, LeafData hζ T Y Z (V i) (fee i)) (z : Fin 2 → 𝓞 L),
       (z 1:L) = (z 0:L)*algebraMap E L q →
       ∀ l, Erdos137.Taps.Panel.balanced hF hζ V U fee leaves o z (rows l))
    (hc : prepareRuns hr n q i hζ (Y:=Y) (Z:=Z) V U T fee N o rows det s) :
    requests hr n q i hζ (Y:=Y) (Z:=Z) V U T fee (2*N) rows det s := by
  intro leaves z D X hz hq B hr₀ hs h₁ h₂
  filter_upwards [hc leaves z D X hz hq B hr₀ hs h₁ h₂] with l hl
  obtain ⟨S,hS,hc'⟩ := hl
  exact ⟨S,hS,Erdos137.Taps.Panel.experiment_of_configured hr hF h hζ V U fee leaves o z
    (det l) _ (rows l) _ ht hY hN hz hq (hb leaves z hq l) hc'⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.requests_of_runs
