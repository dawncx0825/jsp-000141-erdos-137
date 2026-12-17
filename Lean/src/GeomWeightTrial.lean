import GeomLatched

/- Install a single array of trial weights for all paths. At an
   attached signal, split off C on the prelude edge. At an ordinary
   column put the extra discount on the reserve variable. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real Newton
open scoped Classical BigOperators

namespace Routing
variable {E X J D : Type} [Field E] {A : Env X} {N : ℕ} {P : Mux E A J D N}
  (R : Routing P) (r : ∀ i, R.ι i → ℝ) (κ M T C u : ℝ) (b : ℕ)

def weights : R.ports b → ℝ :=
  extend _ (fun i j => (R.weight T i j + κ*r i j)/b) (fee C u b)

def torus : R.Vars b → ℝ := fun z =>
  z.elim (-M/κ) (extend _ r (fun _ k => -(b:ℝ)*pen (exp (-2*C)) b k))

theorem shift_eq (hk : 0 < κ) (hu : 0 < u) (hb : 0 < b) :
    (κ / b) • R.torus r κ M C b =
    shiftWeight (R.weights r κ T C u b) (M/b) -
      fill (extend (P.Assign b) (R.w T b) (fee C u b)) +
    (κ/u) • fill (extend (P.Assign b) (R.w T b) 0 -
      extend (P.Assign b) (R.w T b) (fee C u b)) := by
  funext z
  rcases z with _| (⟨i,j⟩|⟨i,j⟩)
  · change κ / b * (-M/κ) = -(M/b) - 0 + κ/u*0
    field_simp
    ring
  · change κ / b * r i j =
      (R.weight T i j + κ*r i j)/b - R.weight T i j / b +
        κ/u * (R.weight T i j / b - R.weight T i j / b)
    ring
  · change κ / b * (-(b:ℝ) * pen (exp (-2*C)) b j.val) =
      fee C u b i j.val - fee C u b i j.val + κ/u * (0-fee C u b i j.val)
    unfold Hermite.fee
    field_simp
    ring

end Routing

namespace Gather
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ}
  (C : ℝ) (ρ : Routing.Radii ((G.mux P).grid g n))

def adjust : ∀ p, (routing G P g n).ι p → ℝ
  | ⟨.inl i,f⟩ => fun (t : ((G.mux P).grid g n).Term ⟨.inl i,f⟩) =>
      if t.2.isSome then (P.win i).tau else ρ ⟨.inl i,f⟩ t.1
  | ⟨.inr i,f⟩ => Prelude.radii C (fun j => ∑ k ∈ Iic j, ρ ⟨.inr i,f⟩ k)

theorem adjust_path (p : Paths G D n) (t : ((G.mux P).grid g n).Term p) :
    ∑ j ∈ (routing G P g n).path p ((routing G P g n).slot p t), adjust G P g C ρ p j =
      (∑ k ∈ Iic t.1, ρ p k) + if t.2.isSome then 0 else (((G.mux P).grid g n).win p).tau := by
  rcases p with ⟨i,f⟩
  rcases i with i|i
  · exact Routing.split_radius (P := (G.mux P).grid g n) ⟨.inl i,f⟩
      (fun t => if t.2.isSome then (P.win i).tau else ρ ⟨.inl i,f⟩ t.1)
      _ (fun _ => rfl) (fun _ => rfl) t
  · have h : (((G.mux P).grid g n).win ⟨.inr i,f⟩).tau = 0 := rfl
    rw [h,ite_self,add_zero]
    exact Prelude.total_radius C (fun j => ∑ k ∈ Iic j, ρ ⟨.inr i,f⟩ k) t.1

theorem head (p : Paths G D n) : ∃ j, ∀ t, j ∈
    (routing G P g n).path p ((routing G P g n).slot p t) := by
  rcases p with ⟨i,f⟩
  rcases i with i|i
  · exact ⟨((0,none) : ((G.mux P).grid g n).Term ⟨.inl i,f⟩), Routing.split_head _⟩
  · refine ⟨(0 : Fin (n+1+2)),fun t => ?_⟩
    change (0 : Fin (n+1+2)) ∈ Iic t.1.succ
    exact mem_Iic.mpr (Fin.zero_le _)

end Gather
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Routing.shift_eq
#print axioms Erdos137.Relative.Multiplex.Gather.adjust_path
#print axioms Erdos137.Relative.Multiplex.Gather.head
