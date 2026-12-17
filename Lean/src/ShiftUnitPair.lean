import ShiftStationary
import ShiftWeights
import ShiftFinance
import ShiftBilinCarry

namespace Erdos137.Shift.Band
open Erdos137.Relative Finset Pair Filter
noncomputable section
variable {X M : ℕ} {Y : ℝ} (hm : M.Prime) (h : (ZMod M)ˣ)

theorem empty_bilin (hy : 1 ≤ Y) (G : Rows) :
    bilin M 1 Y (fun _ => emptyTest) G = 0 := by
  have he : Expansion (∅ : Finset Unit) (fun _ => 1) (fun _ => emptyTest) (fun _ => G) := by
    refine ⟨by simp,?_⟩
    intro j a y f
    rw [sum_empty,JumpTest.ends]
    exact sum_eq_zero fun i _ => by change (0:ℝ) * _ = 0; rw [zero_mul]
  rw [he.linear M one_pos hy G,sum_empty]

theorem unit_pair (z : Bool × Cell X) (T : Probe M) (hy : 1 ≤ Y) :
    bilin M 1 Y (unitTest hm h z) T.J = unitFee hm h z T Y := by
  by_cases hw : left z.2 < right z.2
  · have he : unitTest hm h z = family hm (turnBy h z.1)
        (slope_info hm z.2).1 (slopes hw hm) := by funext j; simp [unitTest,hw]
    rw [he,unitFee,ite_eq_left hw,bilin_family hm _ _ _ one_pos hy (slope_info hm z.2).2.2]
  · have he : unitTest hm h z = fun _ => emptyTest := by funext j; simp [unitTest,hw]
    rw [he,unitFee,ite_eq_right hw,empty_bilin hy]

theorem unit_balance (z : Bool × Cell X) (T : Probe M) :
    Balanced (fun Y => normPair M (max X Y) (unitTest hm h z) T.J) := by
  apply ((unitFee_balanced hm h z T).mul ((2*((tags M).card:ℝ))⁻¹)).congr
  filter_upwards [eventually_ge_atTop (X:ℝ),eventually_ge_atTop (1:ℝ)] with Y hx hy
  rw [max_eq_right hx,normPair,unit_pair hm h z T hy,div_eq_mul_inv,mul_comm]

def entry (z : Bool × Cell X) (T : Probe M) : ErrorTerm :=
  ⟨_,unit_balance hm h z T⟩

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.unit_pair
#print axioms Erdos137.Shift.Band.unit_balance
