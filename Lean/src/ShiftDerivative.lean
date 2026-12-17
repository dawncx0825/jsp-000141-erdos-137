import ShiftKernel

namespace Erdos137.Shift
open Real Set Filter Topology
noncomputable section

def near (p u : ℝ) := if p < u then (log p - log (u-p))/2 - Trace.gammaZero
  else (log (p-u)-log p)/2
def far (p u : ℝ) := (log p - log (p+u))/2

lemma log_recip_diff {p u : ℝ} (hp : 0 < p) (hu : p < u) :
    log u⁻¹ - log (p⁻¹-u⁻¹) = log p - log (u-p) := by
  have hx := hp.trans hu
  rw [inv_sub_inv hp.ne' hx.ne',Real.log_div (sub_pos.mpr hu).ne' (by positivity),
    Real.log_mul hp.ne' hx.ne',Real.log_inv]
  ring

lemma near_deriv {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (hne : p ≠ u) :
    HasDerivAt (fun t => -sameEnd p⁻¹ t⁻¹) (near p u/u^2) u := by
  have hh : HasDerivAt (sameEnd p⁻¹) (near p u) u⁻¹ := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [near,ite_eq_left h,← log_recip_diff hp h]
      exact same_lt (inv_pos.mpr hu) (by simpa only [one_div] using one_div_lt_one_div_of_lt hp h)
    have hh := same_gt (inv_pos.mpr hu) (x:=p⁻¹)
      (by simpa only [one_div] using one_div_lt_one_div_of_lt hu h)
    rw [near,ite_eq_right h.not_gt]
    convert hh using 1
    have he : log (u⁻¹-p⁻¹) = log (p-u) - (log u + log p) := by
      rw [inv_sub_inv hu.ne' hp.ne',Real.log_div (sub_pos.mpr h).ne' (by positivity),
        Real.log_mul hu.ne' hp.ne']
    rw [he,Real.log_inv]; ring
  convert (hh.comp u ((hasDerivAt_id' u).inv hu.ne')).neg using 1
  · rfl
  ring

lemma far_deriv {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    HasDerivAt (fun t => -oppEnd p⁻¹ t⁻¹) (far p u/u^2) u := by
  have he : log u⁻¹ - log (p⁻¹+u⁻¹) = log p - log (p+u) := by
    rw [show p⁻¹+u⁻¹ = (p+u)/(p*u) by field_simp; ring,
      Real.log_div (add_pos hp hu).ne' (by positivity),Real.log_mul hp.ne' hu.ne',Real.log_inv]
    ring
  have hh := opp_deriv (inv_pos.mpr hp) (inv_pos.mpr hu)
  rw [he] at hh
  convert (hh.comp u ((hasDerivAt_id' u).inv hu.ne')).neg using 1
  · rfl
  unfold far
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.near_deriv
#print axioms Erdos137.Shift.far_deriv
