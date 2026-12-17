import ShiftMajor

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
noncomputable section

lemma entropy_scale {X : ℝ} (hX : 0 < X) (y : ℝ) :
    entropy (X*y) = X*entropy y + X*y*log X := by
  by_cases h : y = 0
  · simp [entropy,h]
  rw [entropy,entropy,Real.log_mul hX.ne' h]
  ring

lemma prim_scale {X : ℝ} (hX : 0 < X) (u : ℝ) :
    prim X u = numerator 1 (u/X) / (2*u) := by
  have he : numerator X u = X*numerator 1 (u/X) := by
    let y := u/X
    have h1 : X*(1-y) = X-u := by unfold y; field_simp
    have h2 : X*(1+y) = X+u := by unfold y; field_simp
    have hy : X*y = u := mul_div_cancel₀ _ hX.ne'
    have h := entropy_scale hX y
    rw [hy] at h
    rw [numerator,numerator,← h1,← h2,entropy_scale hX,entropy_scale hX,h]
    change X * entropy (1-y) + X*(1-y)*log X - (X * entropy (1+y) + X*(1+y)*log X) +
      2 * (X * entropy y + u*log X) = X*(entropy (1-y)-entropy (1+y)+2*entropy y)
    rw [← hy]
    ring
  rw [prim,he,show 2*X*u=X*(2*u) by ring,mul_div_mul_left _ _ hX.ne']

lemma prim_start (a : ℝ) : Tendsto (fun X => prim X a) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℝ => a/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (((numerator_cont 1).tendsto 0).comp ht).div_const (2*a)
  rw [show numerator 1 0 = 0 by simp [numerator,entropy],zero_div] at h
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun X hx => (prim_scale hx a).symm)

lemma prim_end : Tendsto (fun X => prim X X) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℝ => (numerator 1 1 / 2)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  rw [prim_scale hx,div_self hx.ne',div_div]

theorem major_vanish {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => ∫ t in a..X, major X t / t^2) atTop (𝓝 0) := by
  have h := prim_end.sub (prim_start a)
  rw [sub_zero] at h
  exact h.congr' ((eventually_ge_atTop a).mono fun X hx => (major_value ha hx).symm)

end
end Erdos137.Shift
#print axioms Erdos137.Shift.major_vanish
