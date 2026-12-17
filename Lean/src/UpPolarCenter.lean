import UpPolarCross
import Mathlib.Analysis.Convex.Jensen
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  {t d e m : ℝ}


theorem candidate_average {α : Type} [Fintype α] [Nonempty α]
    {F R M P Q T : α → Read L (fun _ => A.prod B)}
    {U : α → ℝ → Read L (fun _ => B)}
    (h : ∀ i, Crossing (F i) (R i) (M i) (U i))
    (hT : ∀ i, Read.Interp (1/2) (P i) (Q i) (T i))
    (hf : ∀ i, F i ≤ P i) (hr : ∀ i, R i ≤ Q i)
    (D : α → Read L (fun _ => A)) (V : Read L (fun _ => B))
    (hD : ∀ i, (D i).left (fun _ => B) ≤ T i) (hV : ∀ i, V.right (fun _ => A) ≤ T i)
    (h₀ : ∀ i, U i 0 ≤ V) :
    (combined univ V U (fun _ => (Fintype.card α:ℝ)⁻¹)).cost - V.cost ≤
      ∑ i : α, (Fintype.card α:ℝ)⁻¹ •
        ((1/2 : ℝ) • (P i).cost + (1/2 : ℝ) • (Q i).cost - (D i).cost - V.cost) := by
  let w := (Fintype.card α:ℝ)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  have h₁ : ∑ _i : α, w • V.cost = V.cost := by
    rw [← Finset.sum_smul]
    simp [w,nsmul_eq_mul,Fintype.card_ne_zero]
  refine le_trans (sub_le_sub (combined_mean univ V (fun i => (h i).vary)) (le_refl V.cost)) ?_
  have he : (∑ i, w • (combined univ V U (Pi.single i 1)).cost) - V.cost =
      ∑ i, w • ((combined univ V U (Pi.single i 1)).cost - V.cost) := by
    simp only [smul_sub,sum_sub_distrib,h₁]
  rw [he]
  refine sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (sub_le_sub ?_ le_rfl) hw
  refine (Read.cost_mono (isolated_cost i V h₀)).trans (le_sub_iff_add_le'.mpr ?_)
  exact crossing_cost (h i) (hT i) (hf i) (hr i) (D i) V (hD i) (hV i)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.candidate_average
