import UpPolarDetach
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

def Varies (U : ℝ → Read L (fun _ => B)) : Prop :=
  ∀ {x y t : ℝ}, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    t ∈ Set.Icc (0:ℝ) 1 → Read.Interp t (U x) (U y) (U ((1-t)*x+t*y))

variable {α : Type} (S : Finset α)
  {U : α → ℝ → Read L (fun _ => B)} (V : Read L (fun _ => B))

def combined (U : α → ℝ → Read L (fun _ => B)) (a : α → ℝ) :=
  V ⊔ S.sup fun i => U i (a i)

theorem combined_convex (hU : ∀ i, Varies (U i)) :
    ConvexOn ℝ (Set.Icc (0 : α → ℝ) 1) (fun x => (combined S V U x).cost) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a t ha ht hat
  have h : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  have hc := Read.interp_finset_sup (d:=S) (R₀:=fun i => U i (x i))
    (R₁:=fun i => U i (y i)) (Rm:=fun i => U i ((1-t)*x i+t*y i))
    (fun i _ => hU i ⟨hx.1 i,hx.2 i⟩ ⟨hy.1 i,hy.2 i⟩ h)
  rw [show a = 1-t by linarith]
  exact ((Read.interp_refl t V).sup hc).cost h

theorem combined_mean [Fintype α] [Nonempty α] (hU : ∀ i, Varies (U i)) :
    (combined S V U (fun _ => (Fintype.card α:ℝ)⁻¹)).cost ≤
      ∑ i : α, (Fintype.card α:ℝ)⁻¹ • (combined S V U (Pi.single i 1)).cost := by
  classical
  let w := fun _ : α => (Fintype.card α:ℝ)⁻¹
  have h₀ : ∀ i ∈ univ, 0 ≤ w i := by intros;unfold w; positivity
  have h₁ : ∑ i, w i = 1 := by
    simp [w, nsmul_eq_mul, Fintype.card_ne_zero]
  have hm : ∀ i ∈ univ, (Pi.single i 1 : α → ℝ) ∈ Set.Icc 0 1 := by
    intro i _
    constructor <;> intro j <;> by_cases h : j = i <;> simp [h]
  have he : ∑ i, w i • (Pi.single i 1 : α → ℝ) = fun _ => (Fintype.card α:ℝ)⁻¹ := by
    funext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp [w]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    simp
  have hc := (combined_convex S V hU).map_sum_le h₀ h₁ hm
  rw [he] at hc
  exact hc

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.combined_mean
