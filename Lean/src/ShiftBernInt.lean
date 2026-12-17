import ShiftCarry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Ring.Periodic

namespace Erdos137.Shift
open MeasureTheory Filter
open scoped Interval
noncomputable section

def primitiveSaw (x : ℝ) := (Int.fract x ^ 2 - Int.fract x)/2

theorem primitiveSaw_bound (x : ℝ) : |primitiveSaw x| ≤ 1/8 := by
  have h := Int.fract_nonneg x
  have k := Int.fract_lt_one x
  unfold primitiveSaw
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract x - 1/2)]

theorem saw_int (a b : ℝ) : IntervalIntegrable saw volume a b := by
  have hm : Monotone (fun t : ℝ => (⌊t⌋ : ℝ)) := fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  exact ((continuous_id.intervalIntegrable a b).sub hm.intervalIntegrable).sub intervalIntegrable_const

private theorem saw_short {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∫ t in (0:ℝ)..x, saw t) = (x^2-x)/2 := by
  trans ∫ t in (0:ℝ)..x, t - 1/2
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with t ht
    intro h
    rw [Set.uIoc_of_le hx] at h
    rw [saw,Int.fract_eq_self.mpr ⟨h.1.le,lt_of_le_of_ne (h.2.trans hx') ht⟩]
  rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun y : ℝ => y) volume 0 x from continuous_id.intervalIntegrable ..) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem saw_primitive (x : ℝ) :
    (∫ t in (0:ℝ)..x, saw t) = primitiveSaw x := by
  let g := fun x : ℝ => ∫ t in (0:ℝ)..x, saw t
  have hp : Function.Periodic g 1 := by
    intro x
    unfold g
    rw [← intervalIntegral.integral_add_adjacent_intervals (saw_int 0 1) (saw_int 1 (x+1)),
      saw_short zero_le_one le_rfl,show ((1:ℝ)^2-1)/2=0 by norm_num,zero_add]
    simpa only [Int.fract_add_one,saw,zero_add] using
      (intervalIntegral.integral_comp_add_right (a:=0) (b:=x) saw 1).symm
  have he : g (Int.fract x) = g x := by
    simpa only [mul_one,Int.fract_add_floor] using (hp.int_mul ⌊x⌋ (Int.fract x)).symm
  exact he.symm.trans (saw_short (Int.fract_nonneg _) (Int.fract_lt_one _).le)

theorem integral_saw (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ t in a..b, saw ((n:ℝ)*t)) = (primitiveSaw (n*b) - primitiveSaw (n*a))/n := by
  rw [intervalIntegral.integral_comp_mul_left saw (Nat.cast_ne_zero.mpr hn.ne'),
    ← intervalIntegral.integral_interval_sub_left (saw_int 0 _) (saw_int 0 _),
    saw_primitive,saw_primitive,smul_eq_mul,div_eq_inv_mul]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.integral_saw
