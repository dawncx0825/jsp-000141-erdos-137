import UpChebCommon
import UpChebFull
namespace Erdos137.PrimeSplit
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.Quadratic
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative Erdos137.Up
open NeutralSubstitution (Row Box logBand logBand_lo logBand_hi)
open scoped Classical Topology
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Field E] [NumberField E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [IsGalois F E] [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2=3)
  (S : Finset (FinPlace E)) (hs : baseSupport E a ⊆ S) {J : Type} [Fintype J]
  {t : ℝ} (m : Mesh t) (A : ↥m.s → ℕ) (B : Gal(E/ℚ) → ↥m.s → ℕ) (n : ℕ) (V : J → Gal(E/ℚ) → ↥m.s → ℕ)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "W" => flagMass S fl
local notation "Δ" => halfRate m A E Gal(E/F)



include h hs in
theorem complete_cover {η : ℝ} (hη : 0 < η) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, Covers (Module.finrank ℚ E)
      (required (a:=a) (q:=q) (i:=i) hr S m A B n V η) g hg := by
  exact common h hr S hs m A B n V (distribution E) hη

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.complete_cover
