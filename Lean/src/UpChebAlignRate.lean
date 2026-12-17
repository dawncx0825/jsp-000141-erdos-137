import UpChebPanel
import UpPredict
import UpChebAmounts
import UpChebMass
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Real Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)

open Erdos137.Shift
variable {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  {I : Type} [Fintype I] (V U : I → Actual E)


def discount (Z : Type) (n : ℕ) (X : ℕ) (U : I → Actual E) : Idx Z I → ℝ :=
  fun k => discountDepth n (Module.finrank ℚ E) (Trace.profile X) (fun j => packet hζ 1 t (U j))
    (Sum.elim (fun _ => none) (fun p => some p.2) k)

theorem discount_rate (Z : Type)
    (h : ∀ i g, knots 1 t (U i g) ⊆ m.s)
    (hc : ∀ i g u, 0 < u → (cutVal t g u (U i):ℝ) = observe t (U i) g u)
    (hp : principalRate hF m N X E = (2*N:ℕ)*(Trace.profile X).R) :
    discount (t:=t) hζ Z (2*N) X U =
      rate (Z:=Z) m (offset hF m N X E) (stair m X) (fun i => amounts m (U i)) F (2*N) := by
  funext k
  rcases k with k | ⟨k,j⟩
  · exact hp.symm
  change (packet hζ 1 t (U j)).R / (Module.finrank ℚ E:ℝ) = allRate m (amounts m (U j)) E
  rw [← amp_rate m hζ (U j) (h j) (hc j),← IsGalois.card_aut_eq_finrank ℚ E,
    Nat.card_eq_fintype_card,mul_div_cancel_left₀ _ (by positivity)]

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.discount_rate
