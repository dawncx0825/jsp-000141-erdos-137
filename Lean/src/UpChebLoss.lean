import UpTapDom
import UpChebRunSupply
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



def lossOn (R : Reading E) (P : WindowPrice.System E) (T : Finset (FinPlace E)) :=
  (∑ v ∈ T, v.place.weight * (R.cold P - R.warm P v)) / R.scale

theorem loss_on_le {R : Reading E} (f : ℕ → ℝ → ℝ) (M : Joint.Markers f R)
    (B : ∀ j : Idx Z J, Bundle E (Fin (rank (2*N) j)) R.env)
    (ha : Family.arranged M B (H fl (2*N)) (w fl (2*N)))
    (T : Finset (FinPlace E)) (ht : baseSupport E a ⊆ T) (hu : T ⊆ R.S) :
    lossOn R P.P T ≤ R.loss P.P := by
  apply div_le_div_of_nonneg_right _ R.scale_pos.le
  apply sum_le_sum_of_subset_of_nonneg hu
  intro v hv hn
  apply mul_nonneg v.place.weight_pos.le
  apply sub_nonneg.mpr
  refine Family.unweighted M B (H fl (2*N)) (w fl (2*N)) P.P ha hv ?_
  rintro (k|⟨k,j⟩) l
  · change ((l.val:ℝ) - ((2*N:ℕ):ℝ)/2) * scaleW a v.resPrime ≤ 0
    rw [(extra_null (fun he => hn (ht he))).1,mul_zero]
  exact le_rfl

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.loss_on_le
