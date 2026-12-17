import GeomNeutral

/-! Scalar charges in S, Theorem A.  The choice M=1, Z=y in (A-adjustable)
already has the right asymptotic when the number of pieces stays bounded.
No product formula with these charges is assumed in this module. -/
namespace Erdos137.Relative.Joint
open Real Filter Topology
noncomputable section

def y (Y : ℝ) := √(1+Y^2)
def cStar : ℝ := √((11+3*√17)/2)*exp ((√17-3)/4)
def direct (N : ℕ) (Y : ℝ) :=
  let h : ℝ := ↑(N-1)
  log (y Y) + h * (√(2*(y Y)^2+h^2)+h)/(2*(y Y)^2)
def optimal (N : ℕ) (Y : ℝ) :=
  log ((y Y)^2+cStar*↑(N-1)*y Y)/2

lemma y_pos (Y : ℝ) : 0 < y Y := by unfold y; positivity
lemma y_sq (Y : ℝ) : y Y ^ 2 = 1 + Y^2 := Real.sq_sqrt (by positivity)

lemma y_ge (Y : ℝ) : Y ≤ y Y := by
  nlinarith [y_sq Y,y_pos Y]

private lemma log_gap {Y : ℝ} (hY : 1 ≤ Y) {U : ℝ} (hu : Y^2 ≤ U) :
    0 ≤ log U / 2 - log Y ∧ log U / 2 - log Y ≤ (U-Y^2)/(2*Y^2) := by
  have hy : 0 < Y := by linarith
  have h2 : 0 < Y^2 := by positivity
  have h := log_le_sub_one_of_pos (div_pos (h2.trans_le hu) h2)
  rw [log_div (h2.trans_le hu).ne' h2.ne',log_pow] at h
  have hh := log_le_log h2 hu
  rw [log_pow] at hh
  norm_num at hh h
  refine ⟨by linarith,?_⟩
  rw [div_sub_one h2.ne'] at h
  rw [show (U-Y^2)/(2*Y^2) = (U-Y^2)/Y^2/2 by ring]
  linarith

theorem direct_gap (N : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    0 ≤ direct N Y - log Y ∧ direct N Y - log Y ≤ (1+(↑(N-1) : ℝ))^2/Y := by
  let h : ℝ := ↑(N-1)
  have hh : 0 ≤ h := by unfold h; positivity
  have hy : 0 < Y := by linarith
  have hp := y_pos Y
  have hg := y_ge Y
  have hl := log_gap hY (show Y^2 ≤ (y Y)^2 by rw [y_sq]; linarith)
  rw [log_pow,y_sq] at hl
  norm_num only [Nat.cast_ofNat] at hl
  let z := √(2*(y Y)^2+h^2)
  have hz : z ≤ 2*y Y + h := by
    have hs : z^2 = 2*(y Y)^2+h^2 := sq_sqrt (by positivity)
    nlinarith
  have hz' : 0 ≤ z := by unfold z; positivity
  have h1 : log (y Y) - log Y ≤ 1/Y := by
    refine le_trans (b:= (1+Y^2-Y^2)/(2*Y^2)) (by linarith [hl.2]) ?_
    rw [div_le_div_iff₀ (by positivity) hy]
    nlinarith
  have h2 : h*(z+h)/(2*(y Y)^2) ≤ h*(1+h)/Y := by
    have hA : z+h ≤ 2*(1+h)*y Y := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hy]
    calc
      _ ≤ h*(2*(1+h)*y Y)*y Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA hh) hg hy.le (by positivity)
      _ = _ := by ring
  change 0 ≤ log (y Y) + h*(z+h)/(2*(y Y)^2) - log Y ∧
    log (y Y) + h*(z+h)/(2*(y Y)^2) - log Y ≤ (1+h)^2/Y
  refine ⟨by linarith [hl.1, show 0 ≤ h*(z+h)/(2*(y Y)^2) by positivity],?_⟩
  refine le_trans (b:=1/Y+h*(1+h)/Y) (by linarith) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith) hy.le

theorem optimal_gap (N : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    0 ≤ optimal N Y - log Y ∧ optimal N Y - log Y ≤ (1+cStar*↑(N-1))/Y := by
  have hy : 0 < Y := by linarith
  have hc : 0 ≤ cStar * ↑(N-1) := by unfold cStar; positivity
  have hp := y_pos Y
  have hy' : y Y ≤ 2*Y := by nlinarith [y_sq Y]
  have h := log_gap hY (show Y^2 ≤ (y Y)^2+cStar*↑(N-1)*y Y by
    rw [y_sq]; linarith [mul_nonneg hc hp.le])
  refine ⟨h.1, h.2.trans ?_⟩
  rw [y_sq,div_le_div_iff₀ (by positivity) hy]
  calc
    _ ≤ (2*(1+cStar*↑(N-1))*Y)*Y :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hy' hc]) hy.le
    _ = _ := by ring

theorem direct_limit (N : ℕ) : Tendsto (fun Y => direct N Y - log Y) atTop (𝓝 0) := by
  refine squeeze_zero' (g:=fun Y => (1+(↑(N-1) : ℝ))^2/Y) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with Y h using (direct_gap N h).1
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with Y h using (direct_gap N h).2

end
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.direct_gap
#print axioms Erdos137.Relative.Joint.optimal_gap
#print axioms Erdos137.Relative.Joint.direct_limit
