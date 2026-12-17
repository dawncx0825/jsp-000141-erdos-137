import Erdos137.MixedCosts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos137.Mixed
open Real MeasureTheory Set
noncomputable section

def logTerm (t : ℝ) := t * log t

/-- Positive kernel on two ordered reciprocal bands. Shared endpoints are allowed. -/
def bandGap (a b c d : ℝ) :=
  ∫ t in a..b, ∫ u in c..d, (u-t)⁻¹

def bandReflection (a b c d : ℝ) :=
  ∫ t in a..b, ∫ u in c..d, (t+u)⁻¹

private lemma intLogMinus (a b z : ℝ) :
    IntervalIntegrable (fun t => log (z-t)) volume a b := by
  simpa only [sub_sub_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := z-a) (b := z-b)).comp_sub_left z

private lemma intLogPlus (a b z : ℝ) :
    IntervalIntegrable (fun t => log (t+z)) volume a b :=
  (IntervalIntegrable.comp_add_right_iff (by simp)).mpr intervalIntegral.intervalIntegrable_log'

theorem gap_eq {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    bandGap a b c d = logTerm (d-a) - logTerm (c-a) - logTerm (d-b) + logTerm (c-b) := by
  have h : bandGap a b c d = ∫ t in a..b, log (d-t) - log (c-t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    dsimp only
    have hc := sub_pos.mpr (ht.2.trans_le hbc)
    have hd := sub_pos.mpr (ht.2.trans_le (hbc.trans hcd))
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹) t,
      integral_inv_of_pos hc hd, log_div hd.ne' hc.ne']
  rw [h, intervalIntegral.integral_sub (intLogMinus a b d) (intLogMinus a b c),
    intervalIntegral.integral_comp_sub_left log d, intervalIntegral.integral_comp_sub_left log c,
    integral_log, integral_log]
  unfold logTerm
  ring

theorem reflection_eq {a b c d : ℝ} (hab : a ≤ b) (hac : 0 ≤ a+c) (hcd : c ≤ d) :
    bandReflection a b c d =
      logTerm (b+d) - logTerm (b+c) - logTerm (a+d) + logTerm (a+c) := by
  have h : bandReflection a b c d = ∫ t in a..b, log (t+d) - log (t+c) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    dsimp only
    have hc : 0 < t+c := by linarith [ht.1]
    have hd : 0 < t+d := by linarith
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) t,
      integral_inv_of_pos hc hd, log_div hd.ne' hc.ne']
  rw [h, intervalIntegral.integral_sub (intLogPlus a b d) (intLogPlus a b c),
    intervalIntegral.integral_comp_add_right log d, intervalIntegral.integral_comp_add_right log c,
    integral_log, integral_log]
  unfold logTerm
  ring

/-- The diagonal entropy as the interaction with the interval below the band. -/
def bandDiagonal (a b r : ℝ) :=
  r^2/2 * (bandGap 0 a a b - (b-a)*(eulerMascheroniConstant + log (2*π)))

theorem diagonal_eq {a b : ℝ} (r : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    bandDiagonal a b r =
      r^2/2 * (logTerm b-logTerm a-logTerm (b-a)-(b-a)*(eulerMascheroniConstant+log (2*π))) := by
  unfold bandDiagonal
  rw [gap_eq ha le_rfl hab, sub_self, sub_zero, sub_zero, show logTerm 0 = 0 by simp [logTerm],
    add_zero]

def archIntegral : ℝ :=
  let q : ℝ := 3/25
  let l : ℝ := 3/10
  bandDiagonal q l 1 + bandDiagonal l 1 2 - (1*2/2) * bandGap q l l 1 +
    (1*1/4)*bandReflection q l q l + (1*2/4)*bandReflection q l l 1 +
    (2*1/4)*bandReflection l 1 q l + (2*2/4)*bandReflection l 1 l 1

theorem archIntegral_eq : archIntegral = archCost := by
  unfold archIntegral
  dsimp only
  rw [diagonal_eq _ (by norm_num) (by norm_num), diagonal_eq _ (by norm_num) (by norm_num),
    gap_eq (by norm_num) le_rfl (by norm_num),
    reflection_eq (by norm_num) (by norm_num) (by norm_num),
    reflection_eq (by norm_num) (by norm_num) (by norm_num),
    reflection_eq (by norm_num) (by norm_num) (by norm_num),
    reflection_eq (by norm_num) (by norm_num) (by norm_num),
    show (1:ℝ)*2/2 = 1 by norm_num, one_mul]
  rfl

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.archIntegral_eq
