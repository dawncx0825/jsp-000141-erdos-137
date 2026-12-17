import JSP300.StabilityLocal

namespace Erdos364.Stability
open Real Erdos364.Score Set
open scoped Interval
noncomputable section

theorem inactive_score (d : ℝ) :
    psi 0 d 0 = 7/√3 * min 0 d := by
  have ha : 0 < √3/8 := by positivity
  have hb : 0 < √3 := by positivity
  unfold psi
  rw [mul_zero,sub_zero]
  calc
    _ = ∫ u in (√3/8)..√3, min 0 d * u^(-2:ℤ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      have hp := ha.trans_le hu.1
      simp only [integrand,mul_zero,zero_div,zero_add]
      rcases le_total d 0 with hd|hd
      · have h : d/u ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd hp.le
        simp [min_eq_right hd,min_eq_right h]
        ring
      · have h : 0 ≤ d/u := div_nonneg hd hp.le
        simp [min_eq_left hd,min_eq_left h]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_zpow
          (Or.inr ⟨by norm_num,notMem_uIcc_of_lt ha hb⟩)]
      norm_num
      field_simp
      ring

theorem inactive_three (l : ℝ) (hl : 0 ≤ l) :
    psi 0 (-(l/2)) 0 = localGain 3 0 * l := by
  rw [inactive_score,min_eq_right (by linarith)]
  norm_num [localGain]
  ring

end
end Erdos364.Stability
