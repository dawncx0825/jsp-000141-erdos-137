import UpTensorWidth
import ScalarFrameRound
namespace Erdos137.Calibration
open Finset NumberField Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Reverse Erdos137.Price
open scoped Classical ComplexConjugate
noncomputable section
variable {n : ℕ}
  {A M U : Matrix (Fin n) (Fin n) ℂ} {ν : Fin n → ℝ}
  (ht : A.IsLowerTriangular) (hd : ∀ i, A i i = 1) (hp : ∀ i, 0 < ν i)
  (he : ∀ i j, (A*M) i j = (ν i:ℂ)*U i j) (hu : U*Uᴴ = 1)

include ht hd in
theorem triangular_cancel (e : A * M = diagonal (fun i => (ν i:ℂ))) (i j : Fin n) (hij : i ≤ j) :
    M i j = if i = j then (ν i:ℂ) else 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) e
    change (A*M) i j = diagonal (fun l => (ν l:ℂ)) i j at h
    rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ i),hd,one_mul,diagonal_apply] at h
    · exact h
    intro k _ hk
    rcases lt_or_gt_of_ne hk with hki|hik
    · have hkj := hki.trans_le hij
      rw [ih k hki hkj.le, if_neg hkj.ne,mul_zero]
    rw [ht (show i < k from hik),zero_mul]

include ht hd hp he hu in
theorem residual_min (i : Fin n) :
    ν i ^ 2 ≤ ∑ j, ‖M i j‖ ^ 2 := by
  have h : A * (M * Uᴴ) = diagonal (fun i => (ν i:ℂ)) := by
    have h' : A * M = diagonal (fun i => (ν i:ℂ)) * U := by
      ext i j
      rw [diagonal_mul,he]
    rw [← Matrix.mul_assoc,h',Matrix.mul_assoc,hu,Matrix.mul_one]
  have h₁ := triangular_cancel ht hd h i i le_rfl
  rw [if_pos rfl, Matrix.mul_apply] at h₁
  have h₂ : ν i ≤ ∑ j, ‖M i j‖ * ‖U i j‖ := by
    have hc := norm_sum_le univ (fun k => M i k * Uᴴ k i)
    rw [h₁,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp _)] at hc
    simpa only [norm_mul,conjTranspose_apply,norm_star] using hc
  have h₃ := sum_mul_sq_le_sq_mul_sq univ (fun j => ‖M i j‖) (fun j => ‖U i j‖)
  rw [row_sq U hu,mul_one] at h₃
  exact (pow_le_pow_left₀ (hp _).le h₂ 2).trans h₃

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.residual_min


