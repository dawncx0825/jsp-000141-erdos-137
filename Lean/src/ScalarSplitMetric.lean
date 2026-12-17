import ScalarSplitFrame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Real Finset
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {u : E} (hu : u^2=3)
  (a : ℕ) (j : FinitePlace E → Fin 12)

abbrev Sites (E : Type) [Field E] [NumberField E] (a : ℕ) :=
  ↥(represented E a) × InfinitePlace E

def weightAt (x : Sites E a) :=
  measure x.1.val * (scaleW a (place x.1.val).resPrime * (x.2.mult:ℝ))

def rowsAt (x : Sites E a) := basisRows hu (j x.1.val) x.2

def lengths (u : E) (x : Sites E a) := flagLog u (j x.1.val) x.2

set_option maxHeartbeats 1400000 in
include hu in
theorem bill_eq :
    ∑ x : Sites E a, weightAt a x * lengths a j u x = degree E * chargeSum E a := by
  have h (i : Fin 12) :
      ∑ v : InfinitePlace E, (v.mult:ℝ)*flagLog u i v = degree E * (log 2/2) :=
    ((div_eq_iff deg_pos.ne').mp (mean_flagLog hu i)).trans (mul_comm ..)
  rw [Fintype.sum_prod_type,chargeSum,mul_sum,← sum_attach (represented E a),attach_eq_univ]
  refine sum_congr rfl fun i _ => ?_
  simp only [weightAt,lengths,mul_assoc,← mul_sum,h,chargeAt]
  ring

variable (n : ℕ) (J : Type) [Fintype J] [DecidableEq J]

def graph : GraphMetric E (Coordinates n J) J :=
  actualMetric n J Prod.snd (weightAt a) (rowsAt hu a j)

theorem graph_fits :
    (graph hu a j n J).Fits (blockForm n J (split u)) n (degree E) (chargeSum E a) :=
  actual_fits n J Prod.snd (weightAt a) (rowsAt hu a j) (split u)
    (split_one hu) (fun x => basis_one hu (j x.1.val) x.2) (lengths a j u)
    (fun x => split_length hu (j x.1.val) x.2) _ _ (bill_eq hu a j)

end
end Erdos137.Scalar.Frame
