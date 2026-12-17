import ShiftBilinOps

namespace Erdos137.Shift.Pair
open Real Finset
noncomputable section
variable {a A B X θ : ℝ}

theorem stairs_ends (hA : 0 < A) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hs : A*a ≤ 1-θ) (hx : 0 < X) (c : ℝ) (f : ℝ → ℝ) :
    (JumpTest.stairs hA hθ hθ' c).ends a X f =
      c*(streak (1-θ) A X (fun p => f p⁻¹) - (⌊A*X+θ⌋:ℝ) * f X⁻¹) := by
  have he : (JumpTest.stairs hA hθ hθ' c).trunc X = range (count (1-θ) (A*X)) := by
    ext n
    rw [JumpTest.mem_trunc]
    change ℕ at n
    change ((n:ℝ)+1-θ)/A ≤ X ↔ n ∈ range (count (1-θ) (A*X))
    rw [mem_range,count,sub_sub_cancel]
    change ((n:ℝ)+1-θ)/A ≤ X ↔ n+1 ≤ ⌊A*X+θ⌋₊
    rw [Nat.le_floor_iff (by positivity),Nat.cast_succ,div_le_iff₀ hA,mul_comm X]
    constructor <;> intro h <;> linarith
  have hh : (⌊A*X+θ⌋:ℝ) * f X⁻¹ = ∑ _k ∈ range (count (1-θ) (A*X)), f X⁻¹ := by
    rw [sum_const,card_range,nsmul_eq_mul,count,sub_sub_cancel,
      ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ A*X+θ),Int.cast_natCast]
  rw [JumpTest.ends,he,streak,hh,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change ℕ at k
  change c*(f (max a (((k:ℝ)+1-θ)/A))⁻¹ - f X⁻¹) = _
  have ht : a ≤ ((k:ℝ)+1-θ)/A := (le_div_iff₀ hA).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  rw [max_eq_right ht,add_sub_assoc]

theorem carry_ends (hb : 0 < B) (hA : B < A) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (ha : 0 < a) (hs : A*a ≤ 1-θ) (hx : a ≤ X) (f : ℝ → ℝ) :
    (JumpTest.carryTest hb hA hθ hθ').ends a X f =
      jumps (1-θ) A B X (fun p => f p⁻¹) := by
  have hp := ha.trans_le hx
  have ht := (mul_le_mul_of_nonneg_right hA.le ha.le).trans hs
  have hc : (A-B)*a ≤ 1-0 := by rw [sub_mul]; linarith [mul_pos hb ha]
  rw [JumpTest.carryTest,JumpTest.plus_ends,JumpTest.plus_ends,stairs_ends _ _ _ hs hp,
    stairs_ends _ _ _ ht hp,stairs_ends _ _ _ hc hp,jumps,sub_sub_cancel,carry]
  simp only [add_zero,sub_zero,Int.cast_sub]
  ring

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.carry_ends
