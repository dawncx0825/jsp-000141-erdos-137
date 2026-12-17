import LocalGlobal

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open scoped Classical
noncomputable section

/-- Remaining filtered comparison, with the finite place hypotheses explicit. -/
def FilteredInput : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {a : ℕ}, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
  ∀ {r ζ I z : K} (hr : r^2=3), ζ^2-r*ζ+1=0 → I^2 = -1 →
    z^12-1=2*I*(a+1:ℕ)*z^6 → I=2*ζ-r →
  let q := Orbit.coord r ζ z
  let E := point r q
  IsGalois ℚ E → IsTotallyComplex E → IsTotallyReal (base r) →
  Module.finrank ℚ (base r) = 2 →
  2 ≤ Module.finrank (base r) E → Module.finrank (base r) E ≤ 12 →
  HeightFormula (a+1) (rootAt r q) (generator r q) → FlagHeights (rootAt r q) →
  ∀ (i : FinitePlace E → Fin 12) (hw : WedgeBound (a+1) i),
    (∀ v, projected (rootAt_sq q hr) (generator r q) (a+1) v (i v)) →
    FlagStable (realFrame i hw) hr → MarkedStable r q →
    let r₀ := integralRoot hr
    let flags := mixedFlag (a+1) r₀ (integralRoot_sq hr) (generator r q) i
    {v : FinPlace E | ¬(flags v).Null}.Finite →
    (∀ (x : Fin 2 → E), x 0 ≠ 0 → x 1 = x 0*generator r q →
      ∀ v, (flags v).Fits r₀ v x) →
    FilteredBound E (a+1)

theorem geometricOfFiltered (h : FilteredInput) : GeometricInput := by
  intro K f nf hg hc a ha hs hb r ζ I z hr hz hi he hI q E hG hC hR hdeg hk hk' hh hf i hw hp hfs hms
  apply frameOfFiltered
  exact h ha hs hb hr hz hi he hI hG hC hR hdeg hk hk' hh hf i hw hp hfs hms
    (finiteFlags _ _ _ _) (actualFits ha hs hr hz hi he i hp)

theorem heightOfFiltered (h : FilteredInput) : HeightInput :=
  heightInput_of_geometry (geometricOfFiltered h)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.heightOfFiltered
