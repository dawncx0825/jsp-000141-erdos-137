import GeomMuxWeights
import GeomEdgePrefix

/- Merge every slot into the coefficient x + ∑ noise, with the
   original alphabet, sectors and taps. This has exactly the chain
   type used by Finish.place. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Real PowerPrice
open scoped Classical BigOperators
variable {K F X J D : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)

def merge (e : K →+* F) (h T : ℝ) (live : Bool) (b : ℝ) :
    Rig F (P.Assign b) (fun _ : D => Fin (N+1)) where
  env := (P.rig e h T live b).env
  tap := (P.rig e h T live b).tap
  tap_zero := (P.rig e h T live b).tap_zero
  top := (P.rig e h T live b).top
  coeff i j x := ∑ a, (P.rig e h T live b).coeff i (j,a) x
  integral i j x := by
    change _ ∈ integralClosure ℤ F
    exact sum_mem fun a _ => (P.rig e h T live b).integral i (j,a) x

variable {B : Type} [Field B]
def duplicate (z : D → Fin (N+1) → B) (i : D) (t : P.Term i) := z i t.1

theorem merge_signal (e : K →+* F) (h T : ℝ) (live : Bool) (b : ℝ)
    (σ : F →+* B) (z : D → Fin (N+1) → B) :
    (merge P e h T live b).signal σ z = (P.rig e h T live b).signal σ (duplicate P z) := by
  funext i x
  change (∑ j, z i j * σ (∑ a, (P.rig e h T live b).coeff i (j,a) x)) =
    ∑ t : Fin (N+1) × Option (P.Piece i), z i t.1 * σ ((P.rig e h T live b).coeff i t x)
  rw [Fintype.sum_prod_type]
  simp only [map_sum,Finset.mul_sum]

variable [Finite X] [Nonempty X]
omit [Nonempty X] in
theorem merge_cost (e : K →+* F) (h T : ℝ) (live : Bool) (b : ℝ)
    (p : PriceAt B) (σ : F →+* B) (z : D → Fin (N+1) → B) :
    (merge P e h T live b).cost p σ z = (P.rig e h T live b).cost p σ (duplicate P z) := by
  unfold Rig.cost Rig.charge Rig.body Rig.leg
  rw [merge_signal]
  rfl

def slope (h T : ℝ) (β : D → Fin (N+1) → ℝ) (u : ℝ)
    (i : D) (x : Fin (N+1)) := increment (baseScore P h T β i) x / u

omit [Finite X] [Nonempty X] in
theorem merge_route {e : K →+* F} {h T : ℝ} {live : Bool} {b u : ℝ}
    (β : D → Fin (N+1) → ℝ) {a : Arena F B} {p : PriceAt B} (ha : a.Generic p)
    (i : D) (t : P.Term i) :
    p.av (duplicate P ((chain (merge P e h T live b)).route
      (vars (P.Assign b) a (slope P h T β u))) i t) = exp (-(P.score h T 0 β i t / u)) := by
  change p.av (∏ j ∈ Iic t.1, vars (P.Assign b) a (slope P h T β u) i j) = _
  rw [map_prod]
  simp_rw [av_vars ha,slope,← Real.exp_sum,sum_neg_distrib,← sum_div,sum_increment]
  simp [baseScore,Mux.score]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.merge_cost
#print axioms Erdos137.Relative.Multiplex.merge_route
