import JSP300.StabilityLocal

namespace Erdos364.Stability
open Real Set MeasureTheory
open scoped Interval
noncomputable section
variable {a b c d w u : ℝ}

def layer (d w u : ℝ) : ℝ := min w (d/u) / u

lemma layer_integrable (ha : 0 < a) (hb : 0 < b) (d w : ℝ) :
    IntervalIntegrable (layer d w) volume a b := by
  have hu (x : ℝ) (hx : x ∈ [[a,b]]) : x ≠ 0 := ne_of_mem_of_not_mem hx (notMem_uIcc_of_lt ha hb)
  apply ContinuousOn.intervalIntegrable
  unfold layer
  exact (ContinuousOn.inf (f := fun _ : ℝ => w) (g := fun u => d/u) continuousOn_const (ContinuousOn.div continuousOn_const continuousOn_id hu)).div continuousOn_id hu

lemma layers (hd : d ≤ c) (hu : 0 < u) (w : ℝ) :
    integrand c d w u = layer d w u + layer (2*c-d) w u := by
  have h : d/u ≤ (2*c-d)/u := div_le_div_of_nonneg_right (by linarith) hu.le
  have e : 2*c/u = d/u + (2*c-d)/u := by ring
  unfold integrand layer
  rw [← add_div,e]
  congr 1
  rcases le_total w (d/u) with hw|hw
  · rw [min_eq_left hw,min_eq_left (hw.trans h),
      min_eq_left (le_min (by linarith) (by linarith))]
    ring
  · rw [min_eq_right hw]
    rcases le_total w ((2*c-d)/u) with hw'|hw'
    · rw [min_eq_left hw',min_eq_right (show w+d/u ≤ d/u+(2*c-d)/u by linarith),
        min_eq_right (by linarith)]
      ring
    · rw [min_eq_right hw',min_eq_left (show d/u+(2*c-d)/u ≤ w+d/u by linarith),
        min_eq_right (by linarith)]

lemma layer_integral (ha : 0 < a) (hw : 0 < w)
    (hl : a ≤ d/w) (hu : d/w ≤ b) :
    (∫ u in a..b, layer d w u) = w*log ((d/w)/a) + w - d/b := by
  have hm := ha.trans_le hl
  have hb := hm.trans_le hu
  have hd : 0 < d := (div_pos_iff_of_pos_right hw).mp hm
  have hlo : (∫ u in a..d/w, layer d w u) = w * log ((d/w)/a) := by
    rw [← integral_inv_of_pos ha hm,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl] at hx
    have hh : w ≤ d/x := (le_div_iff₀ (ha.trans_le hx.1)).mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hw).mp hx.2)
    rw [layer,min_eq_left hh,div_eq_mul_inv]
  have hhi : (∫ u in d/w..b, layer d w u) = w - d/b := by
    calc
      _ = ∫ x in d/w..b, d * x^(-2:ℤ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hu] at hx
        have hh : d/x ≤ w := (div_le_iff₀ (hm.trans_le hx.1)).mpr
          (by rw [mul_comm]; exact (div_le_iff₀ hw).mp hx.1)
        rw [layer,min_eq_right hh]
        norm_num [zpow_neg]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_zpow
          (Or.inr ⟨by norm_num,notMem_uIcc_of_lt hm hb⟩)]
        norm_num
        field_simp
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (layer_integrable ha hm d w) (layer_integrable hm hb d w),hlo,hhi]
  ring

theorem layer_sum (hd : d ≤ c) (hw : 0 < w)
    (hl : √3/8 ≤ d/w) (hu : (2*c-d)/w ≤ √3) :
    psi c d w - w*log 2 =
      w*log ((d/w/(√3/8))*((2*c-d)/w/(√3/8))) + 2*w - 2*c/√3 - log 8*w - w*log 2 := by
  have hm : d/w ≤ (2*c-d)/w := div_le_div_of_nonneg_right (by linarith) hw.le
  have ha : 0 < √3/8 := by positivity
  have hb : 0 < √3 := by positivity
  have he : (∫ u in (√3/8)..√3, integrand c d w u) =
      ∫ u in (√3/8)..√3, layer d w u + layer (2*c-d) w u := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (hl.trans (hm.trans hu))] at hx
    exact layers hd (ha.trans_le hx.1) _
  unfold psi
  rw [he,intervalIntegral.integral_add (layer_integrable ha hb _ _) (layer_integrable ha hb _ _),
    layer_integral ha hw hl (hm.trans hu),layer_integral ha hw (hl.trans hm) hu,
    log_mul (div_pos (ha.trans_le hl) ha).ne' (div_pos (ha.trans_le (hl.trans hm)) ha).ne']
  ring

end
end Erdos364.Stability
