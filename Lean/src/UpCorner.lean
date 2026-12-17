import UpBlock
import ScalarCoreTrace
import ShiftFixed

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Shift.Band Erdos137.Relative Erdos137.Scalar.Core Finset
open scoped Classical
noncomputable section
variable {X : ℕ}

theorem cell_endpoints (i : Cell X) : (left i)⁻¹ = hi i ∧ (right i)⁻¹ = lo i := by
  unfold left right hi lo Scalar.Core.upper Scalar.Core.lower
  split <;> simp [one_div]

theorem reflected_rect (i j : Cell X) : rect oppEnd i j / 2 = -reflect i j := by
  unfold reflect rect diff oppEnd Scalar.Core.opp Trace.logPart Mixed.logTerm
  ring

theorem same_rect (i j : Cell X) :
    rect sameEnd i j / 2 = (if i=j then diag i else 0) - Scalar.Core.gap i j := by
  have he : rect sameEnd i j / 2 + rect oppEnd i j / 2 =
      Trace.stepCost (lo i) (hi i) (lo j) (hi j) := by
    have h (x y : ℝ) : sameEnd x y = 2*Trace.endpoint x y - oppEnd x y :=
      eq_sub_of_add_eq (split_endpoint x y)
    unfold rect diff Trace.stepCost
    simp_rw [h]
    ring
  rw [reflected_rect,step_eq] at he
  linarith only [he]

theorem core_block (K : ℝ → ℝ → ℝ) (v w : Cell X → ℝ) :
    block 1 X 1 X K (fixed v) (fixed w) =
      ∑ i, ∑ j, v i * w j * rect K i j := by
  rw [block,fixed_ends _ _ le_rfl]
  refine sum_congr rfl fun i _ => ?_
  rw [fixed_ends _ _ le_rfl,fixed_ends _ _ le_rfl,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [(cell_endpoints i).1,(cell_endpoints i).2,(cell_endpoints j).1,(cell_endpoints j).2]
  unfold rect diff
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.same_rect
#print axioms Erdos137.Up.reflected_rect
#print axioms Erdos137.Up.core_block
