import ShiftAverage

namespace Erdos137.Shift
open Real MeasureTheory Filter Topology
noncomputable section

variable {m : ℕ} {A B X Y : ℝ}

lemma rank_between (hm : 1 ≤ m) (hb : 0 < B) (ha : B < A) (hx : 0 < X) (hy : X ≤ Y) :
    |rankMoment m A B Y - rankMoment m A B X| ≤ 1/X := by
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < m*A := mul_pos (zero_lt_one.trans_le hM) (hb.trans ha)
  let a := min X (1/(m*A))
  have hl : 0 < a := lt_min hx (by positivity)
  have hs : m*A*a ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hp]
    exact min_le_right _ _
  have h1 := moments hM hb ha hl (show a ≤ X from min_le_left ..) hs
  have h2 := moments hM hb ha hl ((min_le_left ..).trans hy) hs
  have h3 := h1.2.1.symm.trans h2.2.1
  have h4 : IntervalIntegrable (fun u : ℝ => 1/u^2) volume X Y := by
    have hc : ContinuousOn (fun u : ℝ => 1/u^2) (Set.uIcc X Y) :=
      continuousOn_const.div (continuousOn_id.pow 2) (fun _ hu =>
        pow_ne_zero _ ((lt_min hx (hx.trans_le hy)).trans_le hu.1).ne')
    exact hc.intervalIntegrable
  have h5 := intervalIntegral.integral_add_adjacent_intervals h1.2.1 h3
  rw [h1.2.2.2,h2.2.2.2] at h5
  have he := intervalIntegral.integral_mono_on hy h3 h4 (fun t ht =>
    div_le_div_of_nonneg_right (meanCarry_range hm hb ha (hx.le.trans ht.1)).2 (sq_nonneg _))
  rw [inv_integral hx (hx.trans_le hy)] at he
  have hn := intervalIntegral.integral_nonneg (μ:=volume) hy (f:=fun u => meanCarry m A B u / u^2)
    (fun t ht => div_nonneg (meanCarry_range hm hb ha (hx.le.trans ht.1)).1 (sq_nonneg _))
  rw [abs_le]
  constructor <;> linarith [one_div_pos.mpr (hx.trans_le hy),one_div_pos.mpr hx]

theorem rank_error (hm : 1 ≤ m) (hb : 0 < B) (ha : B < A) (hx : 0 < X) :
    |rankMoment m A B X - mass m A B| ≤ 1/X := by
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  rw [abs_sub_comm]
  exact le_of_tendsto ((rankMoment_lim hM hb ha).sub_const (rankMoment m A B X)).abs
    ((eventually_ge_atTop X).mono fun _ hy => rank_between hm hb ha hx hy)

end
end Erdos137.Shift
#print axioms Erdos137.Shift.rank_error
