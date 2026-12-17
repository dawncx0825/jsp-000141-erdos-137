import UpChebRun
import UpAverageFee
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq J] [Fintype J] [Fintype Z]
  [IsGalois F E] {K : Type} [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  [Algebra K E] [IsScalarTower F K E] {r : 𝓞 F} (hr : r^2=3)
  (hF : Module.finrank ℚ F = 2) {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i) {X Y G N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  {S : Signals J E X Y G}

  (L : GraphIndex J (Coordinates (2*N) J) → Coordinates (2*N) J → 𝓞 E)
  {o : Option J → ℕ} (P : Joint.Common E) (z : Fin 2 → 𝓞 E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => discount (t:=t) hζ Z (2*N) X U
local notation "ord" => readingOrder (n:=2*N) hζ V U fee D A
local notation "out" => fun j => amounts A.m (U j)


namespace Run
variable (c : Run Z S o N)
local notation "test₀" => c.test (a:=a) (q:=q) (i:=i) (t:=t) hr hζ U L

def read := S.read hζ V U fee D A test₀

include h in
set_option maxHeartbeats 1450000 in
theorem supply
    (hc : Multiplex.Calibrated.Realization P S.κ S.hk)
    (hX : 9 ≤ X) (hN : 0 < 2*N)
    (hz : (z 0:E) ≠ 0) (hu : (z 1:E) = (z 0:E)*algebraMap K E q)
    (he : Δ = rate (Z:=Z) A.m (offset hF A.m N X E) (stair A.m X) out F (2*N))
    (hr' : routed hF A.m N X L o ord z out)
    (hv : c.valid (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z) :
    (c.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L).Supplies P.P := by
  refine commands_supply hr hF h hζ V U fee D A S c.B L o c.d c.hs c.ht c.T c.aux c.pure
    P z ord hc hv.1 hX hN hz hu he hr' hv.2.1 ?_
  intro v h₁ h₂ b hb
  exact hv.2.2 v h₁ h₂ b hb

end Run
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Run.supply
