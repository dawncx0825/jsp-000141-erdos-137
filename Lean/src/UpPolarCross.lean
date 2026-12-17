import UpPolarCurve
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


structure Crossing (F R M : Read L (fun _ => A.prod B))
    (U : ℝ → Read L (fun _ => B)) : Prop where
  midpoint : Read.Interp (1/2) F R M
  detach : Detached M (U 1)
  vary : Varies U

variable {α : Type} (S : Finset α)
  {F R M : α → Read L (fun _ => A.prod B)}
  {U : α → ℝ → Read L (fun _ => B)}

theorem crossing_sup (h : ∀ i, Crossing (F i) (R i) (M i) (U i)) :
    Crossing (S.sup F) (S.sup R) (S.sup M) (fun x => S.sup fun i => U i x) := by
  refine ⟨Read.interp_finset_sup (fun i _ => (h i).midpoint),
    detached_sup S (fun i => (h i).detach),?_⟩
  intro x y t hx hy ht
  exact Read.interp_finset_sup fun i _ => (h i).vary hx hy ht

theorem crossing_cost {f r m : Read L (fun _ => A.prod B)}
    {s : ℝ → Read L (fun _ => B)} (h : Crossing f r m s)
    {P Q T : Read L (fun _ => A.prod B)}
    (hT : Read.Interp (1/2) P Q T) (hf : f ≤ P) (hr : r ≤ Q)
    (D : Read L (fun _ => A)) (V : Read L (fun _ => B))
    (hD : D.left (fun _ => B) ≤ T) (hV : V.right (fun _ => A) ≤ T) :
    D.cost + (V ⊔ s 1).cost ≤ (1/2 : ℝ) • P.cost + (1/2 : ℝ) • Q.cost := by
  have hc := ((hT.sup h.midpoint).cost (by norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1))
  rw [sup_eq_left.mpr hf,sup_eq_left.mpr hr,show (1:ℝ) - 1/2 = 1/2 by norm_num] at hc
  obtain ⟨E,hE⟩ := h.detach
  apply le_trans _ hc
  refine Read.cost_decouple' (hD.trans le_sup_left) E ?_
  refine Read.le_iff.mpr fun W w hw => World.sees_right.mpr ⟨hw.assigns,World.sees_sup.mpr ?_⟩
  obtain ⟨ht,he⟩ := World.sees_sup.mp hw
  obtain ⟨ht,hm⟩ := World.sees_sup.mp ht
  exact ⟨(World.sees_right.mp (ht.mono hV)).2,
    (World.sees_right.mp ((World.sees_sup.mpr ⟨hm,he⟩).mono hE)).2⟩

theorem isolated_cost [Fintype α] (i : α) (V : Read L (fun _ => B))
    (h : ∀ j, U j 0 ≤ V) :
    combined univ V U (Pi.single i 1) ≤ V ⊔ U i 1 := by
  refine sup_le le_sup_left (Finset.sup_le fun j _ => ?_)
  by_cases he : j = i
  · subst j; simpa using (le_sup_right : U i 1 ≤ V ⊔ U i 1)
  simp only [Pi.single_eq_of_ne he]
  exact (h j).trans le_sup_left
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.crossing_sup
#print axioms Erdos137.Calibration.crossing_cost
