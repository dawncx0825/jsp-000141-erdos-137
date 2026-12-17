import UpChebPositive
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
    (U : Actual E)

def amounts (g : Gal(E/ℚ)) (l : ↥m.s) := cutVal t g l.val U

theorem counts (g : Gal(E/ℚ))
    (hc : ∀ u : ℝ, 0 < u → (cutVal t g u U:ℝ) = observe t U g u)
    (l : ↥m.s) : (amounts m U g l:ℝ) = (U g).eval l.val := by
  have ht := (m.lt _ l.property).trans_le (m.top _ l.property)
  rw [amounts,hc l.val (m.band l).pos,observe,if_pos ht]

theorem amp_sum (h : ∀ g, knots 1 t (U g) ⊆ m.s)
    (hc : ∀ g u, 0 < u → (cutVal t g u U:ℝ) = observe t U g u) :
    (packet hζ 1 t U).R =
      ∑ g, ∑ l, (amounts m U g l:ℝ)*(m.band l).width := by
  change galRank 1 t U = _
  refine sum_congr rfl fun g _ => ?_
  rw [m.second_eq _ (h g)]
  simp_rw [counts m U g (hc g)]

theorem amp_rate (h : ∀ g, knots 1 t (U g) ⊆ m.s)
    (hc : ∀ g u, 0 < u → (cutVal t g u U:ℝ) = observe t U g u) :
    Fintype.card Gal(E/ℚ) * allRate m (amounts m U) E = (packet hζ 1 t U).R := by
  rw [amp_sum m hζ U h hc]
  unfold allRate nominal
  rw [← sum_div,mul_div_cancel₀ _ (by positivity)]

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.amp_rate
