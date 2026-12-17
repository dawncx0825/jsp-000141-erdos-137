import UpChebTrial
import UpRoute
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
  (o : Option J → ℕ) (P : Joint.Common E) (z : Fin 2 → 𝓞 E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => discount (t:=t) hζ Z (2*N) X U
local notation "ord" => readingOrder (n:=2*N) hζ V U fee D A
local notation "out" => fun j => amounts A.m (U j)



open Filter Erdos364.CoverField
variable (s : GraphScale J J) (det rate₀ η : ℝ)

variable (R : J → Coordinates (2*N) J → E)
  (j₀ : FinitePlace E → Fin 12)

def configured :=
  ∀ (d : J → ℕ) (H : Coordinates (2*N) J → Coordinates (2*N) J → 𝓞 E),
    (∀ i, 0 < d i) → ∀ hi : ∀ i b, IsIntegral ℤ ((d i:E)*R i b),
    let g := scheduled (topRoot (E:=E) hr) a j₀ (2*N) o
    let Q := fun v => rawGraph v (fun i => (packet hζ 1 t (V i)).B/degree E) R d H
    ∀ (P : Joint.Common E) (A : Arrangement hζ V U fee D)
      (η : ℝ), 0 < η →
      calibrated (a:=a) (q:=q) (i:=i) hr hζ V U fee D A (graphRows R d H hi) o
        P z (g.scale Q d 1) det rate₀ η

def balanced :=
  ∀ (d : J → ℕ) (H : Coordinates (2*N) J → Coordinates (2*N) J → 𝓞 E)
    (hi : ∀ i b, IsIntegral ℤ ((d i:E)*R i b)), (∀ i, d i ≠ 0) →
    ∀ A : Arrangement hζ V U fee D,
      (∀ Z' : Type, discount (t:=t) hζ Z' (2*N) X U =
        rate (Z:=Z') A.m (offset hF A.m N X E) (stair A.m X)
          (fun j => amounts A.m (U j)) F (2*N)) ∧
      routed hF A.m N X (graphRows R d H hi) o
        (readingOrder (n:=2*N) hζ V U fee D A) z (fun j => amounts A.m (U j))

include h in
theorem experiment_of_configured (ht : 1 ≤ t) (hX : 9 ≤ X) (hN : 0 < 2*N)
    (hz : (z 0:E) ≠ 0) (hu : (z 1:E) = (z 0:E)*algebraMap K E q)
    (hb : balanced hF hζ V U fee D o z R)
    (hc : configured (a:=a) (q:=q) (i:=i) hr hζ V U fee D o z det rate₀ R j₀) :
    experiment hζ V U fee D (2*N) a (algebraMap F E (r:F)) R det rate₀ := by
  refine ⟨scheduled (topRoot (E:=E) hr) a j₀ (2*N) o,
    scheduled_fits _ _ _ _ _,?_⟩
  intro d H hd hi Q P A η hη
  obtain ⟨he,hr'⟩ := hb d H hi (fun i => (hd i).ne') A
  exact trial_of_calibrated hr hF h hζ V U fee D A (graphRows R d H hi) o P z _ det
    rate₀ η ht hX hN hz hu he hr' hη (hc d H hd hi P A η hη)

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.experiment_of_configured
