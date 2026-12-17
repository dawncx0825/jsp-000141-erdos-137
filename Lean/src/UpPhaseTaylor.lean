import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
namespace Erdos137.Phase
open Filter Finset MvPolynomial
open scoped Classical Topology
noncomputable section

def taylor (n : ℕ) (z : ℂ) := ∑ i ∈ range n, z^i / i.factorial

theorem taylor_uniform (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ z : ℂ, ‖z‖ ≤ B →
      ‖Complex.exp z - taylor n z‖ < ε := by
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop B).mul_const (2:ℝ)
  rw [zero_mul] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const hε,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*B))]
    with n hn hl hr
  refine ⟨hn, fun z hz => ?_⟩
  have hh : ‖z‖ / n.succ ≤ 1 / (2:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),Nat.cast_succ]
    change 2*B ≤ (n:ℝ) at hr
    linarith
  exact (Complex.exp_bound' hh).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n)
        (Nat.cast_nonneg _)) (by norm_num)) hl)

variable {I : Type} (p : MvPolynomial I ℂ)

def approxExp (n : ℕ) :=
  (∑ i ∈ range n, p ^ i * C ((i.factorial:ℂ)⁻¹)) - 1

theorem eval_approxExp (n : ℕ) (x : I → ℂ) :
    eval x (approxExp p n) = taylor n (eval x p) - 1 := by
  simp [approxExp,taylor,div_eq_mul_inv]

theorem zero_exp {n : ℕ} (hn : 0 < n) : taylor n 0 = 1 := by
  unfold taylor
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp
  exact fun i _ hi => by simp [zero_pow hi]

end
end Erdos137.Phase
#print axioms Erdos137.Phase.taylor_uniform
#print axioms Erdos137.Phase.eval_approxExp
#print axioms Erdos137.Phase.zero_exp
