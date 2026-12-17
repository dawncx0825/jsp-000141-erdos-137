import UpTensorError
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Erdos137.Calibration
open Real Finset Filter
open scoped Classical Topology
noncomputable section

theorem small_tail (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (x^4)^(2*k)*exp (-(x^4)) ≤ 1 := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*k)).comp
    (tendsto_pow_atTop (by decide : 4 ≠ 0) (α:=ℝ))
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx => hx.le

theorem growth (H : ℝ) (hH : 0 ≤ H) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ M R ε δ : ℝ, 0 ≤ M → M ≤ (x^4)^k → R ≤ M → R ≤ x →
    ε ≤ x^7 → δ ≤ x^7 → remainder H (x^2) M R ε δ ≤ (4*H+6)*x^7 := by
  filter_upwards [small_tail k,eventually_ge_atTop (1:ℝ)] with x hs hx
  intro M R ε δ hm hb hr hR hε hδ
  have hx' : 0 ≤ x := by linarith
  have h₁ : M*R+M*M ≤ 2*(x^4)^(2*k) := by
    rw [mul_comm 2 k,pow_mul]
    nlinarith [mul_le_mul_of_nonneg_left hr hm,pow_le_pow_left₀ hm hb 2]
  have h₂ : (M*R+M*M)*(2*exp (-(x^4))) ≤ 4 := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*exp (-(x^4)))).trans ?_
    linarith
  have h₃ := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ H*x^6)
  unfold remainder
  rw [← pow_mul x 2 2]
  norm_num
  linarith [one_le_pow₀ hx (n:=7)]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.growth
