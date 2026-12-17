import UpPolarResidual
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


def Pool (claim : Read L (fun _ => B) → Prop) :=
  ∃ U : σ → ℝ → Read L (fun _ => B), (∀ i, Attached (P i) (Q i) V (U i)) ∧
    ∀ Z, combined univ V U (fun _ => (Fintype.card σ:ℝ)⁻¹) ≤ Z → claim Z

variable {P Q V} {C D : Read L (fun _ => B) → Prop}

theorem attached_zero {p q : Read L (fun _ => A.prod B)} :
    Attached p q V (fun _ => ⊥) := by
  let f := fun _ : Empty => (fun _ : ℝ => (⊥ : Read L (fun _ => B)))
  simpa only [Finset.sup_empty] using
    Attached.collect (P:=p) (Q:=q) (V:=V) (U:=f) ∅ (fun i => i.elim)

theorem Pool.single {i : σ} {U : ℝ → Read L (fun _ => B)}
    (h : Attached (P i) (Q i) V U)
    (hc : ∀ Z, U (Fintype.card σ:ℝ)⁻¹ ≤ Z → C Z) : Pool P Q V C := by
  let W := fun j : σ => if j = i then U else fun _ => ⊥
  refine ⟨W,fun j => ?_,fun Z hZ => hc Z (le_trans ?_ hZ)⟩
  · by_cases e : j = i
    · simpa [W,e] using h
    simpa [W,e] using (attached_zero (p:=P j) (q:=Q j) (V:=V))
  unfold combined
  refine le_sup_of_le_right ?_
  exact le_sup_of_le (mem_univ i) (by simp [W])

theorem Pool.both (hc : Pool P Q V C) (hd : Pool P Q V D) :
    Pool P Q V (fun Z => C Z ∧ D Z) := by
  obtain ⟨U,hU,hc⟩ := hc
  obtain ⟨W,hW,hd⟩ := hd
  refine ⟨_,fun i => (hU i).join (hW i),fun Z hZ => ⟨hc Z (le_trans ?_ hZ),hd Z (le_trans ?_ hZ)⟩⟩
  · exact sup_le_sup le_rfl (Finset.sup_mono_fun fun _ _ => le_sup_left)
  exact sup_le_sup le_rfl (Finset.sup_mono_fun fun _ _ => le_sup_right)

theorem Pool.all {α : Type} [Finite α] {C : α → Read L (fun _ => B) → Prop}
    (h : ∀ i, Pool P Q V (C i)) : Pool P Q V (fun Z => ∀ i, C i Z) := by
  letI := Fintype.ofFinite α
  choose U hu hc using h
  refine ⟨_,fun j => Attached.collect univ fun i => hu i j,fun Z hZ i => hc i Z (le_trans ?_ hZ)⟩
  refine sup_le_sup le_rfl (Finset.sup_mono_fun fun j _ => ?_)
  exact Finset.le_sup (f:=fun a => U a j (Fintype.card σ:ℝ)⁻¹) (mem_univ i)

theorem Pool.use (hc : Pool P Q V C) {T : σ → Read L (fun _ => A.prod B)}
    (hT : ∀ i, Read.Interp (1/2) (P i) (Q i) (T i))
    (D : σ → Read L (fun _ => A))
    (hD : ∀ i, (D i).left (fun _ => B) ≤ T i) (hV : ∀ i, V.right (fun _ => A) ≤ T i) :
    ∃ Z, V ≤ Z ∧ C Z ∧ Z.cost - V.cost ≤ ∑ i : σ, (Fintype.card σ:ℝ)⁻¹ •
        ((1/2 : ℝ) • (P i).cost + (1/2 : ℝ) • (Q i).cost - (D i).cost - V.cost) := by
  obtain ⟨U,ha,hub⟩ := hc
  exact ⟨_,le_sup_left,hub _ le_rfl,Attached.average ha hT D hD hV⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Pool.single
#print axioms Erdos137.Calibration.Pool.both
#print axioms Erdos137.Calibration.Pool.all
#print axioms Erdos137.Calibration.Pool.use

