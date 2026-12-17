import JSP300.Frame
import Mathlib.Analysis.Complex.Basic

namespace Erdos364.ArchRoot
open Real Erdos364.Score

variable {n : ℕ} {z I : ℂ}

lemma h_pos (hn : 1 < n) : 0 < h n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  unfold h
  exact div_pos (Real.log_pos (hn'.trans_le (le_add_of_nonneg_right (sqrt_nonneg _))))
    (by norm_num)

private lemma power_pair (hn : 1 < n) :
    exp (2*h n)^6 + exp (-2*h n)^6 = (2:ℝ)*n ∧
    exp (2*h n)^6 * exp (-2*h n)^6 = 1 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hprod : exp (2*h n)^6 * exp (-2*h n)^6 = 1 := by
    rw [← mul_pow,← exp_add,show 2*h n + -2*h n = 0 by ring,exp_zero,one_pow]
  refine ⟨?_,hprod⟩
  let a := √((n:ℝ)^2-1)
  have hs : a^2 = (n:ℝ)^2-1 := sq_sqrt (by nlinarith)
  have htop : exp (2*h n)^6 = (n:ℝ)+a := by
    rw [← Real.exp_nat_mul]
    change exp (↑(6:ℕ)*(2*(log ((n:ℝ)+a)/12))) = (n:ℝ)+a
    rw [show (↑(6:ℕ):ℝ)*(2*(log ((n:ℝ)+a)/12)) = log ((n:ℝ)+a) by norm_num; ring]
    exact exp_log (by unfold a; positivity)
  have hbot : exp (-2*h n)^6 = (n:ℝ)-a := by
    apply mul_left_cancel₀ (show exp (2*h n)^6 ≠ 0 by positivity)
    rw [hprod,htop]; nlinarith
  rw [htop,hbot]; ring

/-- Exact factorization of the degree-twelve cover at an infinite place. -/
theorem factor (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    z^6 = I*↑(exp (2*h n)^6) ∨ z^6 = I*↑(exp (-2*h n)^6) := by
  obtain ⟨hs,hp⟩ := power_pair hn
  have hs' : (↑(exp (2*h n)^6):ℂ) + ↑(exp (-2*h n)^6) = 2*(n:ℂ) := by
    rw [← Complex.ofReal_add,hs]; push_cast; rfl
  have hp' : (↑(exp (2*h n)^6):ℂ) * ↑(exp (-2*h n)^6) = 1 := by
    rw [← Complex.ofReal_mul,hp,Complex.ofReal_one]
  rw [← sub_eq_zero,← sub_eq_zero (a:=z^6),← mul_eq_zero]
  linear_combination he - I*z^6*hs' + I^2*hp' + hi

/-- The archimedean moduli are the two reciprocal radii of the cover. -/
theorem modulus (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ‖z‖ = exp (2*h n) ∨ ‖z‖ = exp (-2*h n) := by
  have hu : ‖I‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
    rw [← norm_pow,hi,norm_neg,norm_one,one_pow]
  have step (t : ℝ) (ht : z^6 = I*↑(exp t^6)) : ‖z‖ = exp t := by
    apply (pow_left_inj₀ (norm_nonneg _) (exp_pos _).le (by decide : 6 ≠ 0)).mp
    rw [← norm_pow,ht,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  exact (factor hn hi he).imp (step _) (step _)

theorem norm_ne_one (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ‖z‖ ≠ 1 := by
  have hpos := h_pos hn
  rcases modulus hn hi he with h|h
  · rw [h]; exact (one_lt_exp_iff.mpr (by linarith)).ne'
  · rw [h]; exact (exp_lt_one_iff.mpr (by linarith)).ne

theorem log_norm (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    log (1+‖z‖^2) = log ‖z‖ + 2*splitHeight n := by
  unfold splitHeight
  rcases modulus hn hi he with h|h
  · have hp : 1+exp (2*Score.h n)^2 = exp (4*Score.h n)*(1+exp (-4*Score.h n)) := by
      rw [mul_add,mul_one,← Real.exp_add,show 4*Score.h n + -4*Score.h n = 0 by ring,
        Real.exp_zero,← Real.exp_nat_mul]
      norm_num
      ring_nf
    rw [h,hp,log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp]
    ring
  · rw [h,← Real.exp_nat_mul,log_exp]
    norm_num
    ring_nf

end Erdos364.ArchRoot
