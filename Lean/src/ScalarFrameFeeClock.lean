import ScalarFrameFeeEmbedding

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section

def angular (G : ℕ) := (exp (-(log G)^4))^2/100

theorem angular_pos (G : ℕ) : 0 < angular G := by unfold angular; positivity

theorem angular_slack {G : ℕ} (h : 1 ≤ log G) :
    4*((log G)^2 - log (angular G)) ≤ 32*(log G)^4 := by
  have h₀ : log 100 ≤ 5 := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<100) (by norm_num : (100:ℝ) ≤ 2^7)
    rw [Real.log_pow] at he
    norm_num at he
    linarith only [he,Real.log_two_lt_d9]
  unfold angular
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,Real.log_exp]
  norm_num
  linarith only [h₀,one_le_pow₀ h (n:=4),pow_le_pow_right₀ h (by decide : 2 ≤ 4)]

theorem clock_large :
    ∀ᶠ G : ℕ in atTop, 301 ≤ log G ∧ (log G)^2 ≤ (G:ℝ)/2 := by
  filter_upwards [go.eventually (eventually_ge_atTop 301),
    go.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop 2)),
    eventually_gt_atTop (0:ℕ)] with G h he hg
  change 2 ≤ exp (log G) / (log G)^2 at he
  rw [Real.exp_log (by positivity),le_div_iff₀ (pow_pos (by linarith : 0 < log G) 2)] at he
  exact ⟨h,by linarith⟩

/-- The C4 depth condition for every new band, independently of the
chosen residue prime, once the clock has separated the frequencies. -/
theorem new_tile_low {G : ℕ} (hG : 301 ≤ log G) (hG' : (log G)^2 ≤ (G:ℝ)/2)
    {M : ℝ} (D : Band) (hD : D.hi ≤ M) (p : Nat.Primes) :
    (G:ℝ)^300 * D.hi ≤ M * exp ((G:ℝ)/2) * log p.val := by
  have hp : (1:ℝ)/2 ≤ log p.val := by
    have hp' := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ p.val by exact_mod_cast p.property.two_le)
    linarith only [hp',Real.log_two_gt_d9]
  have hg : 0 < (G:ℝ) := by
    by_contra! h
    have he := le_antisymm h (Nat.cast_nonneg G)
    rw [he,Real.log_zero] at hG
    norm_num at hG
  have hx : (G:ℝ)^300 * 2 ≤ exp ((G:ℝ)/2) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (by positivity) (by norm_num),Real.log_pow,Real.log_exp]
    norm_num
    nlinarith only [hG,hG',Real.log_two_lt_d9]
  have ht : (G:ℝ)^300 ≤ exp ((G:ℝ)/2) * log p.val :=
    (by linarith only [hx] : (G:ℝ)^300 ≤ exp ((G:ℝ)/2)*(1/2)).trans
      (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
  rw [mul_comm _ D.hi,mul_assoc]
  exact mul_le_mul hD ht (by positivity) (D.hi_pos.le.trans hD)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms angular_slack
#print axioms clock_large
#print axioms new_tile_low
