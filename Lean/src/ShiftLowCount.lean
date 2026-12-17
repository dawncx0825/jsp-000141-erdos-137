import ShiftCarry
import MeanConvolution

namespace Erdos137.Shift
open Finset Real
open scoped ArithmeticFunction
noncomputable section

def rowCount (M j : ℕ) (v : ℝ) := ⌊v+label M j⌋₊
def lowCount (M j : ℕ) (v : ℝ) (n : ℕ) :=
  ∑ i ∈ Ico 1 M, if (n*i)%M = j then (rowCount M i (v/n) : ℝ) else 0
def lowFree (M j : ℕ) (v : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊M*v⌋₊, Λ n * lowCount M j v n

variable {M j : ℕ} {v : ℝ}

theorem row_iff (hj : 1 ≤ j) (hm : j ≤ M) (hv : 0 ≤ v) (k : ℕ) :
    k < rowCount M j v ↔ k*M+j ≤ ⌊M*v⌋₊ := by
  have hp : (0:ℝ) < M := by exact_mod_cast hj.trans hm
  have h1 : (j:ℝ) ≤ M := by exact_mod_cast hm
  have hl : 0 ≤ label M j := sub_nonneg.mpr ((div_le_one hp).mpr h1)
  change k+1 ≤ ⌊v+label M j⌋₊ ↔ _
  rw [Nat.le_floor_iff (add_nonneg hv hl),Nat.le_floor_iff (by positivity)]
  unfold label
  push_cast
  rw [show (k:ℝ)+1 ≤ v+(1-j/M) ↔ (j:ℝ)/M ≤ v-k by constructor <;> intro h <;> linarith,
    div_le_iff₀ hp]
  constructor <;> intro h <;> nlinarith

theorem residue_sum (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) (g : ℕ → ℝ) :
    ∑ q ∈ Ioc 0 ⌊M*v⌋₊, (if q%M = j then g q else 0) =
      ∑ k ∈ range (rowCount M j v), g (k*M+j) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => k*M+j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(row_iff hj hm.le hv k).mp
      (mem_range.mp hk)⟩,?_⟩
    rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hm]
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_right (hj.trans hm.le) (Nat.add_right_cancel he)
  · intro q hq
    obtain ⟨h0,he⟩ := mem_filter.mp hq
    have hz : q/M*M+j = q := by rw [← he,mul_comm,Nat.div_add_mod]
    exact ⟨q/M,mem_range.mpr ((row_iff hj hm.le hv _).mpr (by rw [hz]; exact (mem_Ioc.mp h0).2)),hz⟩

theorem lowCount_eq (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) (n : ℕ) :
    lowCount M j v n =
      ∑ q ∈ Ioc 0 (⌊M*v⌋₊ / n), if (n*q)%M = j then (1:ℝ) else 0 := by
  have hp : 0 < M := hj.trans hm.le
  have hq : ⌊M*v⌋₊ / n = ⌊M*(v/n)⌋₊ := by rw [← mul_div_assoc,Nat.floor_div_natCast]
  rw [hq,lowCount]
  let g (q : ℕ) := if (n*q)%M = j then (1:ℝ) else 0
  trans ∑ i ∈ Ico 1 M, ∑ q ∈ Ioc 0 ⌊M*(v/n)⌋₊, if q%M = i then g q else 0
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    rw [residue_sum hi hi' (div_nonneg hv (Nat.cast_nonneg n))]
    have he (k : ℕ) : (n*(k*M+i))%M = (n*i)%M := by
      rw [mul_add,← mul_assoc,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    simp only [g,he,sum_const,card_range,nsmul_eq_mul]
    split <;> simp
  · rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    by_cases hh : q%M=0
    · have hz : (n*q)%M=0 := by rw [Nat.mul_mod,hh,mul_zero,Nat.zero_mod]
      simp [g,hz,show 0 ≠ j by omega]
    · have hu : q%M ∈ Ico 1 M := mem_Ico.mpr ⟨Nat.pos_of_ne_zero hh,Nat.mod_lt _ hp⟩
      rw [sum_ite_eq,if_pos hu]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.lowCount_eq
