import ScalarFramePredictedSweep
import Mathlib.Basic.Complex.BigOperators

namespace Erdos137.Scalar.Frame.Cold
open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X]

def OrthogonalInputs (f : I → X → ℂ) : Prop :=
  ∀ i j, j ≠ i → (𝔼 x, f i x * conj (f j x)) = 0

theorem second_moment {f : I → X → ℂ} (h : OrthogonalInputs f) (w : I → ℂ) :
    (𝔼 x, ‖∑ i, w i * f i x‖ ^ 2) = ∑ i, ‖w i‖^2 * 𝔼 x, ‖f i x‖ ^ 2 := by
  have hs (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_expect,hs,map_sum,sum_mul_sum,
    expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [mul_expect]
    exact expect_congr rfl fun x _ => by rw [map_mul]; ring
  intro j _ hj
  have e (x : X) : w i * f i x * conj (w j * f j x) =
      w i * conj (w j) * (f i x * conj (f j x)) := by rw [map_mul]; ring
  simp_rw [e,← mul_expect,h i j hj,mul_zero]

theorem moment_bound {f : I → X → ℂ} (h : OrthogonalInputs f) (w : I → ℂ)
    (S : I → ℝ) (hf : ∀ i, (𝔼 x, ‖f i x‖ ^ 2) ≤ S i ^ 2) :
    (𝔼 x, ‖∑ i, w i * f i x‖ ^ 2) ≤ ∑ i, ‖w i‖^2 * S i ^ 2 := by
  rw [second_moment h]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (by positivity)

variable {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

def centered (r : ∀ i, D i → ℂ) (i : I) (x : ∀ i, D i) : ℂ := r i (x i) - 𝔼 z, r i z

theorem centered_orthogonal (r : ∀ i, D i → ℂ) : OrthogonalInputs (centered r) := by
  intro i j hj
  let f (y : D i) := r i y - 𝔼 z, r i z
  let g (z : ∀ j : {j // j ≠ i}, D j) := conj (r j (z ⟨j,hj⟩) - 𝔼 y, r j y)
  refine (Fintype.expect_equiv (Equiv.piSplitAt i D) _ (fun p => f p.1 * g p.2)
    (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp only [← mul_expect, ← expect_mul, f, expect_sub_distrib, Fintype.expect_const, sub_self,
    zero_mul]

theorem centered_bound (r : ∀ i, D i → ℂ) (S : I → ℝ)
    (hr : ∀ i x, ‖r i x‖ ≤ S i) (i : I) :
    (𝔼 x, ‖centered r i x‖ ^ 2) ≤ (2 * S i)^2 := by
  refine expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hr i _) ?_)
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun z _ => hr i z)

end
end Erdos137.Scalar.Frame.Cold
