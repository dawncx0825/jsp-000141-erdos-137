import UpChebCalibrated
import UpChebCool
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone WindowPrice
open Erdos137.Up Erdos137.Relative Erdos137.PrimeSplit
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical Topology
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Field E] [NumberField E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [IsGalois F E] [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2=3)
  {J Z : Type} [Fintype J] [Fintype Z]
  {t : ℝ} (m : Mesh t) (hF : Module.finrank ℚ F = 2) (N X : ℕ)
  {I : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  (V : J → Gal(E/ℚ) → ↥m.s → ℕ)
  {R : Reading E} (P : Joint.Common E) (M : Joint.Markers loose R)
  (W : ∀ i : Idx Z J, Bundle E (Fin (rank (2*N) i)) R.env)
  (z : Fin 2 → 𝓞 E)
  (A : I → Erdos137.Scalar.Frame.Coordinates (2*N) J → 𝓞 E)
  (o : Option J → ℕ) (Q : Gal(E/ℚ) → ↥m.s → I → ℕ)
  (Φ : Z → (I ⊕ Erdos137.Scalar.Frame.Coordinates (2*N) J → 𝓞 E) →ₗ[𝓞 E] (R.X → 𝓞 E))

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => rate (Z:=Z) m (offset hF m N X E) (stair m X) V F (2*N)

include h in
set_option maxHeartbeats 1050000 in
theorem channel [IsTotallyComplex E]
    (hp : Multiplex.Calibrated.Realization P R.κ R.κ_pos)
    (hS : baseSupport E a ⊆ R.S) (hX : 9 ≤ X) (hN : 0 < 2*N)
    (hz : (z 0:E) ≠ 0) (hu : (z 1:E) = (z 0:E)*algebraMap K E q)
    (ha : Family.arranged M W (H fl (2*N)) (w fl (2*N)))
    (hd : R.discounted = M.G.test + Family.taps W Δ)
    (hr' : routed hF m N X A o Q z V) (hw : wired N W Φ)
    (hv : ∀ v ∉ R.S, regular A v)
    (hs : ∀ v ∉ R.S, normal F v z (algebraMap K E q) → ∀ b, b ∈ Set.Ioc (0:ℝ) 1 →
      staged m N A o Q W Φ v b) : R.Supplies P.P := by
  obtain ⟨B,hB⟩ := common_band m
  obtain ⟨δ,hδ,hδ'⟩ := short_exists hF m N X V
  have hmain := main_pos (E:=E) hF m N X hX hN
  refine calibratedSupply h hr m (stair m X) (offset hF m N X E) V P M W z hp hS hB hδ
    hz hu ha hd hmain.ne' ?_
  intro v h₁ h₂ b hb
  exact fed_of_routed hF m N X A o Q z V W Φ v b δ hz hr' hw (hv v h₁)
    hb.1.le (hs v h₁ h₂ b hb) hδ'

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.channel
