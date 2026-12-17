import Erdos137.Gain

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real MeasureTheory
noncomputable section
namespace Erdos137.Beal

/-- Specialize the logarithmic change of variable of OpenAI's
Beal/Cyclic/Gain.lean to the band [1,1/q). -/
theorem psiBand (F : Flag) (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    F.psi (band q hq hu) = ∫ t in (0:ℝ)..-log q,
      min F.w (min (2 * F.c * exp (-t) - F.w) (F.d * exp (-t))) := by
  have hpre : exp ⁻¹' (band q hq hu) = Set.Ico 0 (-log q) := by
    ext t
    change (1 ≤ exp t ∧ exp t < 1/q) ↔ 0 ≤ t ∧ t < -log q
    rw [← exp_le_exp (x := 0), ← exp_lt_exp (x := t) (y := -log q),
      exp_neg, exp_log hq, exp_zero, one_div]
  rw [Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (neg_nonneg.mpr (log_nonpos hq.le hu.le))]
  simp only [div_eq_mul_inv, exp_neg]

private theorem clipIdentity (x t : ℝ) (ht : 0 ≤ t) :
    min x (min (2*t-x) (1/2*t)) = min x (1/2*t) + min x (3/2*t) - x := by
  simp only [min_def]
  split_ifs <;> linarith

theorem psiClips (F : Flag) (q x : ℝ) (hq : 0 < q) (hu : q < 1)
    (hw : F.w = x * F.c) (hd : F.d = F.c/2) :
    F.psi (band q hq hu) = F.c*(clip q x (1/2) + clip q x (3/2) + log q * x) := by
  have hi (a : ℝ) : IntervalIntegrable (fun t => min x (a * exp (-t))) volume 0 (-log q) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hconst : log q*x = -(∫ _t in (0:ℝ)..-log q, x) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [psiBand, hconst, ← sub_eq_add_neg]
  unfold clip
  rw [← intervalIntegral.integral_add (hi _) (hi _),
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const,
      ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← clipIdentity x _ (exp_pos _).le, mul_min_of_nonneg _ _ F.c_nonneg,
    mul_min_of_nonneg _ _ F.c_nonneg, hw, hd]
  ring_nf

theorem psiTwice (F : Flag) (q : ℝ) (hq : 0 < q) (hu : q ≤ 1/4)
    (hw : F.w = 2*q*F.c) (hd : F.d = F.c/2) :
    F.psi (band q hq (by linarith)) = F.c*(2*q*(1+log (3/(16*q)))) := by
  rw [psiClips F q (2*q) hq _ hw hd, clipInterior hq (by norm_num) (by linarith) (by linarith),
    clipInterior hq (by norm_num) (by linarith) (by linarith)]
  have he : log ((1/2)/(2*q)) + log ((3/2)/(2*q)) + log q = log (3/(16*q)) := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) hq.ne']
    congr 1
    field_simp
    ring
  rw [← he]
  ring

end Erdos137.Beal
