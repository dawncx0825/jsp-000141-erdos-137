import ShiftBilin
namespace Erdos137.Up
open Erdos137.Shift Finset
open scoped Classical
noncomputable section

def block (a b c d : ℝ) (K : ℝ → ℝ → ℝ) (J T : JumpTest) :=
  J.ends a b (fun x => T.ends c d (K x))

theorem block_flip (a b c d : ℝ) (K : ℝ → ℝ → ℝ) (J T : JumpTest) :
    block a b c d K J T = block c d a b (fun x y => K y x) T J := by
  unfold block JumpTest.ends
  simp only [← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {a b t : ℝ}
theorem ends_split (hab : a ≤ b) (hbt : b ≤ t) (J : JumpTest) (f : ℝ → ℝ) :
    J.ends a t f = J.ends a b f + J.ends b t f := by
  have he : J.ends a b f =
      ∑ i ∈ J.trunc t, if J.pos i ≤ b then J.coeff i * (f (max a (J.pos i))⁻¹ - f b⁻¹)
                        else 0 := by
    rw [← sum_filter,JumpTest.ends]
    congr 1
    ext i
    simp only [mem_filter,JumpTest.mem_trunc]
    exact ⟨fun h => ⟨h.trans hbt,h⟩,And.right⟩
  rw [he,JumpTest.ends,JumpTest.ends,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i hh
    rw [max_eq_left hh]
    ring
  rename_i hh
  rw [max_eq_right (le_of_not_ge hh),max_eq_right (hab.trans (le_of_not_ge hh)),zero_add]

theorem split_kernel (hab : a ≤ b) (hbt : b ≤ t) (K : ℝ → ℝ → ℝ) (J T : JumpTest) :
    Pair.kernel a t K J T = block a b a b K J T + block a b b t K J T +
      (block b t a b K J T + block b t b t K J T) := by
  have H (x y : ℝ) : block x y a t K J T = block x y a b K J T + block x y b t K J T := by
    rw [block_flip,block_flip x y a b,block_flip x y b t]
    exact ends_split hab hbt T _
  change block a t a t K J T = _
  rw [← H,← H]
  exact ends_split hab hbt J _

end
end Erdos137.Up
#print axioms Erdos137.Up.split_kernel
