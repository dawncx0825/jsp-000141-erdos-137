import UpPolarAttach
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


def Attached (P Q : Read L (fun _ => A.prod B)) (V : Read L (fun _ => B))
    (U : ℝ → Read L (fun _ => B)) :=
  ∃ F R M, Crossing F R M U ∧ F ≤ P ∧ R ≤ Q ∧ U 0 ≤ V

variable {α : Type} {P Q : Read L (fun _ => A.prod B)} {V : Read L (fun _ => B)}
    {U : α → ℝ → Read L (fun _ => B)}

theorem Attached.collect (S : Finset α) (h : ∀ i, Attached P Q V (U i)) :
    Attached P Q V (fun x => S.sup fun i => U i x) := by
  choose F R M h₁ h₂ h₃ h₄ using h
  exact ⟨_,_,_,crossing_sup S h₁, Finset.sup_le fun i _ => h₂ i,
    Finset.sup_le fun i _ => h₃ i, Finset.sup_le fun i _ => h₄ i⟩

theorem Attached.join {s r : ℝ → Read L (fun _ => B)}
    (hs : Attached P Q V s) (hr : Attached P Q V r) :
    Attached P Q V (fun x => s x ⊔ r x) := by
  let f := fun b : Bool => if b then s else r
  have h : ∀ b, Attached P Q V (f b) := by
    rintro (_|_) <;> simp [f,hs,hr]
  simpa [Finset.sup_insert, f] using Attached.collect ({true,false}:Finset Bool) h

theorem Attached.average [Fintype α] [Nonempty α]
    {P Q T : α → Read L (fun _ => A.prod B)}
    (h : ∀ i, Attached (P i) (Q i) V (U i))
    (hT : ∀ i, Read.Interp (1/2) (P i) (Q i) (T i))
    (D : α → Read L (fun _ => A))
    (hD : ∀ i, (D i).left (fun _ => B) ≤ T i) (hV : ∀ i, V.right (fun _ => A) ≤ T i) :
    (combined univ V U (fun _ => (Fintype.card α:ℝ)⁻¹)).cost - V.cost ≤
      ∑ i : α, (Fintype.card α:ℝ)⁻¹ •
        ((1/2 : ℝ) • (P i).cost + (1/2 : ℝ) • (Q i).cost - (D i).cost - V.cost) := by
  choose F R M h₁ h₂ h₃ h₄ using h
  exact candidate_average h₁ hT h₂ h₃ D V hD hV h₄

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Attached.average
#print axioms Erdos137.Calibration.Attached.collect
#print axioms Erdos137.Calibration.Attached.join
