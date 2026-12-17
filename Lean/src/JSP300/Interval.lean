/-
The log step, harmonic-limit argument and log(2π) comparison below
adapt OpenAI math d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/Beal/Cyclic/BridgeStability.lean lines 20–55,
under Apache-2.0. Changes include the larger cutoff and stronger bound.
-/
import JSP300.Score
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

namespace Erdos364.Score
open Filter Topology Real
noncomputable section

private lemma log_step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

private lemma euler_lower : 0.57719 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n:ℝ)⁻¹/2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 64] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 4.7438908 ≤ (harmonic 64 : ℝ) := by norm_num
    have hl := log_pow (2:ℝ) 6
    norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]
    linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination log_step (x := n) (by positivity)

private lemma log_lower : 1.83787 ≤ log (2 * π) := by
  have h : log ((2:ℝ)^37 * (1+0.08743)) ≤ log ((2 * π)^14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318:ℝ)^14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]

private lemma seven : 1.94590 ≤ log 7 := by
  have h : log ((2:ℝ)^87 * (1+0.0195995)) ≤ log ((7:ℝ)^31) :=
    log_le_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.0195995) (by norm_num)]

/-- Quadratic-base normalization in EMW §2, at ratio eight. -/
def theta : ℝ :=
  (8*(1 - eulerMascheroniConstant + log (8/7)) + log 7) / (2*(8-1))
    - log (2*π*exp 1) / 2

theorem theta_upper : theta ≤ -0.962 := by
  unfold theta
  rw [log_div (by norm_num) (by norm_num), log_mul (by positivity) (by positivity), log_exp]
  have h := log_pow (2:ℝ) 3
  norm_num at h
  linarith only [euler_lower,log_lower,seven,h,log_two_lt_d9]

def IntervalEstimate : Prop :=
  ∀ n : ℕ, Triple n → 27.4 ≤ log n →
    total n ≤ (7/√3) * ((log n + log 2)/6 + 0.00009 + log 72 + log 8 + 4*theta)

theorem frame_of_interval (h : IntervalEstimate) : FrameEstimate := by
  intro n hn hl
  apply le_trans (h n hn hl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [theta_upper]

end
end Erdos364.Score
