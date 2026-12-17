import ShiftRow
import ShiftWeak

namespace Erdos137.Shift
open Real Set
noncomputable section

def opp (a : ℝ) := if a = 1 then 1 else 1-a
def edge (a v : ℝ) := if a = 1 then log v/2 else Q a
def count (a v : ℝ) := ⌊v+(1-a)⌋₊

lemma opp_mem {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : opp a ∈ Ioc (0:ℝ) 1 := by
  unfold opp
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  next h => exact ⟨sub_pos.mpr (lt_of_le_of_ne ha.2 h), sub_le_self _ ha.1.le⟩

lemma count_eq {a v : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hv : 0 ≤ v) :
    (count a v:ℝ) + Int.fract (v+(1-a)) = v+(1-a) := by
  unfold count
  rw [← Int.cast_natCast,Int.natCast_floor_eq_floor (add_nonneg hv (sub_nonneg.mpr ha.2)),
    Int.floor_add_fract]

lemma count_next {a v : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hv : 0 ≤ v) :
    (count a v:ℝ)+a ∈ Icc v (v+1) := by
  have he := count_eq ha hv
  exact ⟨by linarith [Int.fract_lt_one (v+(1-a))],by linarith [Int.fract_nonneg (v+(1-a))]⟩

def rowEnd (a v T : ℝ) := archRow a (opp a) v (count a T) (count (opp a) T)

def fixedRow (a v : ℝ) :=
  rising a (count a v) + edge a v - pulse (v+(1-a)) + Trace.gammaZero*(1/2 - (v+(1-a)))

theorem row_eq {a v T : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hv : 0 < v)
    (ht : v ≤ T) (hd : 0 < Int.fract (v+(1-a))) :
    rowEnd a v T = fixedRow a v + tail (count a T+a) (count (opp a) T+opp a) v := by
  have hm : count a v ≤ count a T := Nat.floor_mono (add_le_add_left ht _)
  have he := count_eq ha hv.le
  have hr : rowEnd a v T = rising a (count a v) - count a v*Trace.gammaZero +
      Q (Int.fract (v+(1-a))) + edge a v + tail (count a T+a) (count (opp a) T+opp a) v := by
    unfold rowEnd edge opp
    split
    next h =>
      subst a
      exact arch_plain hv hm hd (Int.fract_lt_one _) (by linarith)
    next h =>
      exact arch_shifted ha.1 (lt_of_le_of_ne ha.2 h) hv.le hm hd
        (Int.fract_lt_one _) (by linarith) _
  rw [hr,fixedRow,pulse,signal,Q]
  linear_combination -Trace.gammaZero * he

theorem row_bound {a A X u : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hA : 0 < A)
    (hu : 0 < u) (hx : u < X) (hd : 0 < Int.fract (A*u+(1-a))) :
    |rowEnd a (A*u) (A*X) - fixedRow a (A*u) + A*Hdiff X u + A*log A*u| ≤ major X u := by
  have hp := (mul_pos hA (hu.trans hx)).le
  rw [row_eq ha (mul_pos hA hu) (mul_le_mul_of_nonneg_left hx.le hA.le) hd,add_sub_cancel_left]
  exact tail_scaled hA (count_next ha hp) (count_next (opp_mem ha) hp) hu.le hx

end
end Erdos137.Shift
#print axioms Erdos137.Shift.row_bound
