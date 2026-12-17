import UpCyclo
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

namespace Erdos137.Up
open NumberField
noncomputable section
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois ℚ K] [IsTotallyComplex K]

theorem over (M : ℕ) [NeZero M] {P : Prop}
    (step : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
      [IsCyclotomicExtension {M} K E], ∀ ζ : E, IsPrimitiveRoot ζ M →
        IntermediateField.adjoin K ({ζ} : Set E) = ⊤ → P) : P := by
  let E := CyclotomicField M K
  obtain ⟨ζ,hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K E (Set.mem_singleton M)
    (NeZero.ne M)
  have hg := generates K hζ
  have : IsGalois ℚ E := galois K hζ hg
  have : IsGalois F E := IsGalois.tower_top_of_isGalois ℚ F E
  have : IsTotallyComplex E := isTotallyComplex_of_algebra K E
  exact step E ζ hζ hg

end
end Erdos137.Up
#print axioms Erdos137.Up.over
