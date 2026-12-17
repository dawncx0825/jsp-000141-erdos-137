import JSP300.Interval
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Score
open Real
noncomputable section

def h (n : ℕ) : ℝ := log (n + √((n:ℝ)^2-1))/12
def splitHeight (n : ℕ) : ℝ := h n + log (1 + exp (-4*h n))/2

private theorem log11200 : log 11200 ≤ 9.34 := by
  have h := le_log_one_add_of_nonneg (x := (2:ℝ)^14/11200-1) (by norm_num)
  rw [add_sub_cancel,log_div (by norm_num) (by norm_num),log_pow] at h
  linarith only [h,log_two_lt_d9]

private theorem log90 : log 90 ≤ 27.4/6 := by
  have h := le_log_one_add_of_nonneg (x := (2:ℝ)^7/90-1) (by norm_num)
  rw [add_sub_cancel,log_div (by norm_num) (by norm_num),log_pow] at h
  linarith only [h,log_two_lt_d9]

theorem h_bounds {n : ℕ} (hn : 1 < n) (hl : 27.4 ≤ log n) :
    log n + 0.62 ≤ 12*h n ∧ 12*h n ≤ log n + log 2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have hn4 : 4 ≤ (n:ℝ) := by
    by_contra! he
    have he' := log_lt_log hp he
    have h4 := log_pow (2:ℝ) 2
    norm_num at h4
    linarith [log_two_lt_d9]
  have hs := sq_sqrt (show 0 ≤ (n:ℝ)^2-1 by nlinarith)
  have h1 : 1.9*n ≤ n + √((n:ℝ)^2-1) := by
    nlinarith [sqrt_nonneg ((n:ℝ)^2-1)]
  have h2 : (n:ℝ) + √((n:ℝ)^2-1) ≤ n*2 := by nlinarith
  have H1 := log_le_log (by positivity) h1
  have H2 := log_le_log (by positivity) h2
  rw [log_mul (by norm_num) hp.ne'] at H1
  rw [log_mul hp.ne' (by norm_num)] at H2
  have h3 : 0.62 ≤ log 1.9 := by
    rw [show (1.9:ℝ) = 1+0.9 by norm_num]
    linarith [le_log_one_add_of_nonneg (x:=0.9) (by norm_num)]
  unfold h
  constructor <;> linarith

theorem split_bound {n : ℕ} (hn : 1 < n) (hl : 27.4 ≤ log n) :
    2*splitHeight n ≤ (log n + log 2)/6 + 0.00009 := by
  obtain ⟨h1,h2⟩ := h_bounds hn hl
  have h3 : 11200 ≤ exp (4*h n) := (log_le_iff_le_exp (by norm_num)).mp
    (by linarith [log11200])
  have h4 : exp (-4*h n) ≤ 0.00009 := by
    rw [neg_mul, exp_neg]
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11200) h3).trans (by norm_num)
  unfold splitHeight
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+exp (-4*h n))]

theorem decay {n : ℕ} (hn : 1 < n) (hl : 27.4 ≤ log n) :
    log n * exp (-2*h n) ≤ 27.4 / 90 := by
  have h0 := (h_bounds hn hl).1
  have h1 : 90 ≤ exp (27.4/6) := (log_le_iff_le_exp (by norm_num)).mp log90
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (log n/6 - 27.4/6)).le
  rw [← exp_add,show 27.4/6 + (log n/6-27.4/6) = log n/6 by ring] at h2
  have h3 : exp (log n/6) ≤ exp (2*h n) := exp_le_exp.mpr (by linarith)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [add_one_le_exp (log n/6 - 27.4/6)]

def errorTerm (n k : ℕ) : ℝ :=
  if k = 12 then 0 else 4*(2/√3)*(log n*exp (-2*h n))

theorem error_bound {n k : ℕ} (hn : 1 < n) (hl : 27.4 ≤ log n)
    (hk : 2 ≤ k) (hk' : k ≤ 12) (hd : k ∣ 24) :
    (7/√3)*log ((k:ℝ)/2) + errorTerm n k ≤ (7/√3)*log 6 := by
  unfold errorTerm
  split
  · rename_i e; subst k; norm_num
  · rename_i hne
    have hsmall : k ≤ 8 := by
      by_contra! hh
      interval_cases k <;> contradiction
    have hk8 : (k:ℝ) ≤ 8 := by exact_mod_cast hsmall
    have hlog := log_le_log (by positivity : 0 < (k:ℝ)/2)
      (show (k:ℝ)/2 ≤ 4 by linarith)
    have hdiff : 0.4 ≤ log 6 - log 4 := by
      rw [← log_div (by norm_num) (by norm_num),show (6:ℝ)/4 = 1+0.5 by norm_num]
      linarith [le_log_one_add_of_nonneg (x:=0.5) (by norm_num)]
    field_simp
    rw [← neg_mul]
    linarith [decay hn hl]

def Comparison : Prop :=
  ∀ n : ℕ, Triple n → 27.4 ≤ log n → ∃ k : ℕ, 2 ≤ k ∧ k ≤ 12 ∧ k ∣ 24 ∧
    total n ≤ (7/√3)*(2*splitHeight n + log ((k:ℝ)/2) + log 8 + log 12 + 4*theta)
      + errorTerm n k

theorem interval_of_comparison (cmp : Comparison) : IntervalEstimate := by
  intro n hn hl
  obtain ⟨k,hk,hk',hd,he⟩ := cmp n hn hl
  have hu := mul_le_mul_of_nonneg_left (split_bound hn.big hl)
    (show (0:ℝ) ≤ 7/√3 by positivity)
  rw [show (72:ℝ) = 6*12 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [he,hu,error_bound hn.big hl hk hk' hd]

theorem height_of_comparison (cmp : Comparison) : HeightBound :=
  height (frame_of_interval (interval_of_comparison cmp))
end
end Erdos364.Score
