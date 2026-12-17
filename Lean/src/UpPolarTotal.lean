import UpPolarClaim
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


variable {σ : Type} [Fintype σ] [Nonempty σ]
  (P Q : σ → Read L (fun _ => A.prod B)) (V : Read L (fun _ => B))


variable {P Q V} {C D : Read L (fun _ => B) → Prop}

theorem Pool.imp (hc : Pool P Q V C) (h : ∀ Z, V ≤ Z → C Z → D Z) : Pool P Q V D := by
  obtain ⟨U,ha,hu⟩ := hc
  exact ⟨U,ha,fun Z hZ => h Z (le_trans le_sup_left hZ) (hu Z hZ)⟩

theorem Pool.each {α : Type} {S : Finset α} {C : α → Read L (fun _ => B) → Prop}
    (h : ∀ i ∈ S, Pool P Q V (C i)) : Pool P Q V (fun Z => ∀ i ∈ S, C i Z) :=
  (Pool.all (C:=fun i : S => C i.val) (fun i => h i.val i.property)).imp
    fun _ _ hh i hi => hh ⟨i,hi⟩

theorem Pool.guard {p : Prop} (h : p → Pool P Q V C) :
    Pool P Q V (fun Z => p → C Z) := by
  by_cases hp : p
  · exact (h hp).imp (fun _ _ hc _ => hc)
  exact ⟨_,fun _ => attached_zero,fun _ _ h' => False.elim (hp h')⟩

open Erdos137.Scalar.Frame.Cold

theorem Pool.total {n : ℕ} {T : σ → Read L (fun _ => A.prod B)}
    (hT : ∀ i, Read.Interp (1/2) (P i) (Q i) (T i))
    (D : σ → Read L (fun _ => A))
    (hD : ∀ i, (D i).left (fun _ => B) ≤ T i) (hV : ∀ i, V.right (fun _ => A) ≤ T i)
    (w : Fin n → Read L (fun _ => B)) (s : Fin n → Asymptotic u)
    (h : ∀ i, Pool P Q V (fun Z => (Z ⊔ w i).cost - Z.cost ≤ s i)) :
    (V ⊔ univ.sup w).cost - V.cost ≤ (∑ i, s i) +
      ∑ i : σ, (Fintype.card σ:ℝ)⁻¹ •
        ((1/2 : ℝ) • (P i).cost + (1/2 : ℝ) • (Q i).cost - (D i).cost - V.cost) := by
  obtain ⟨U,hU,hc⟩ := Pool.all h
  let Z := combined univ V U (fun _ => (Fintype.card σ:ℝ)⁻¹)
  have hu : (Z ⊔ univ.sup w).cost - Z.cost ≤ ∑ i, s i := by
    rw [← progress_cost]
    exact sum_le_sum fun i _ => hc (progress Z w i.val) le_sup_left i
  have h₁ := Read.cost_mono (sup_le_sup (show V ≤ Z from le_sup_left) (le_refl (univ.sup w)))
  exact (sub_le_sub h₁ le_rfl).trans (by
    rw [← sub_add_sub_cancel _ Z.cost]
    exact add_le_add hu (Attached.average hU hT D hD hV))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Pool.each
#print axioms Erdos137.Calibration.Pool.guard
#print axioms Erdos137.Calibration.Pool.total
