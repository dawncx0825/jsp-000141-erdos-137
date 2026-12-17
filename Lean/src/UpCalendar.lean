import UpTolerances
namespace Erdos137.Up.Calendar
open Filter Real
open scoped Topology
noncomputable section

def eps (G : ℕ) := exp (-(log G)^2)
theorem eps_pos (G : ℕ) : 0 < eps G := exp_pos _

def pad (G : ℕ) : Padding where
  z := exp (-eps G)
  pos := exp_pos _
  small := exp_lt_one_iff.mpr (neg_neg_of_pos (eps_pos G))

def batch (G : ℕ) := ⌈exp ((log G)^2)⌉₊
theorem batch_pos (G : ℕ) : 0 < batch G := Nat.ceil_pos.mpr (exp_pos _)

theorem pad_dev (G : ℕ) : 1-(pad G).z ≤ eps G := by
  change 1-exp (-eps G) ≤ _
  linarith [add_one_le_exp (-eps G)]

theorem go : Tendsto (fun G : ℕ => log G) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem decay (m : ℕ) :
    Tendsto (fun G : ℕ => eps G * (G:ℝ)^m) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun G => mul_nonneg (eps_pos G).le
    (by positivity)) ?_ (tendsto_exp_neg_atTop_nhds_zero.comp go)
  filter_upwards [go.eventually (eventually_ge_atTop ((m:ℝ)+1)),
    eventually_gt_atTop (0:ℕ)] with G hG h
  have h₀ : 0 < (G:ℝ) := by positivity
  change eps G * (G:ℝ)^m ≤ exp (-log (G:ℝ))
  rw [eps,show (G:ℝ)^m = exp ((m:ℝ)*log G) by rw [exp_nat_mul,exp_log h₀],
    ← exp_add,exp_le_exp]
  nlinarith [log_nonneg (show (1:ℝ) ≤ G by exact_mod_cast h)]

theorem eps_zero : Tendsto eps atTop (𝓝 0) := by simpa using decay 0

theorem pad_one : Tendsto (fun G => (pad G).z) atTop (𝓝 1) := by
  simpa only [pad,neg_zero,exp_zero,Function.comp_def] using (Real.continuous_exp.tendsto (-0)).comp eps_zero.neg

theorem pad_pow (m : ℕ) : Tendsto (fun G => (1-(pad G).z)*(G:ℝ)^m) atTop (𝓝 0) :=
  squeeze_zero (fun G => mul_nonneg (sub_nonneg.mpr (pad G).small.le) (by positivity))
    (fun G => mul_le_mul_of_nonneg_right (pad_dev G) (by positivity)) (decay m)

theorem log_batch (G : ℕ) (hg : 1 ≤ (G:ℝ)) :
    log (1+(batch G:ℝ)) ≤ log 3 + (G:ℝ)^2 := by
  have hh : 1 ≤ exp ((log G)^2) := one_le_exp_iff.mpr (sq_nonneg _)
  have h : 1+(batch G:ℝ) ≤ 3*exp ((log G)^2) := by
    unfold batch
    linarith [Nat.ceil_lt_add_one (exp_pos ((log G)^2)).le]
  have he := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
  exact he.trans (add_le_add le_rfl (pow_le_pow_left₀ (log_nonneg hg)
    (log_le_self (by positivity)) 2))

theorem pad_log : Tendsto (fun G => (1-(pad G).z)*log (1+(batch G:ℝ))) atTop (𝓝 0) := by
  have hl : Tendsto (fun G => (1-(pad G).z)*log 3 + (1-(pad G).z)*(G:ℝ)^2)
      atTop (𝓝 0) := by
    simpa using ((pad_pow 0).mul_const (log 3)).add (pad_pow 2)
  refine squeeze_zero' (Eventually.of_forall fun G =>
    mul_nonneg (sub_nonneg.mpr (pad G).small.le) (log_nonneg (by simp))) ?_ hl
  filter_upwards [eventually_ge_atTop (1:ℕ)] with G h
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (log_batch G (by exact_mod_cast h))
    (sub_nonneg.mpr (pad G).small.le)

end
end Erdos137.Up.Calendar
#print axioms Erdos137.Up.Calendar.pad_pow
#print axioms Erdos137.Up.Calendar.pad_log
