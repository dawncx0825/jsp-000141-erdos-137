import ScalarMinor
import ScalarBlockMetric

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Finset Matrix Real
open scoped Classical ComplexConjugate
noncomputable section

variable {n k : ℕ}
def gsPrefix (hk : k ≤ n+1) (L : ℝ) := ∑ i, gs n L (desc hk i).val

theorem tri_prefix (hk : k ≤ n+1) (L : ℝ) (c : ℂ) :
    let B := restrict hk (mainBlock n (triangular (exp L) c))
    ‖(B * Bᴴ).det‖ = exp (2 * gsPrefix hk L) := by
  intro B
  have h := tri_upper n (exp L) c
  rw [show B = restrict hk (mainBlock n (triangular (exp L) c)) from rfl,
    minor_eq hk _ h,det_mul,det_conjTranspose,tri_det hk _ h,norm_mul,norm_star,
    norm_prod,two_mul,Real.exp_add,gsPrefix,Real.exp_sum]
  simp_rw [tri_norm]

theorem norm_gram (hk : k ≤ n+1) (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ‖A.det‖ = 1)
    (L : ℝ) (hl : ‖A 0 0‖^2 + ‖A 0 1‖^2 = exp (2*L)) :
    let B := restrict hk (mainBlock n A)
    ‖(B * Bᴴ).det‖ = exp (2 * gsPrefix hk L) := by
  obtain ⟨c,hc⟩ := cholesky A ha L hl
  have h := tri_prefix hk L c
  dsimp only at hc h ⊢
  rw [restrict_gram,main_form,hc,← main_form,← restrict_gram]
  exact h

variable (J : Type) [Fintype J] [DecidableEq J]

def mark (hk : k ≤ n+1) (R : Matrix (Fin 2) (Fin 2) ℂ) :=
  embedMain J (restrict hk (rho n R))

theorem marked_prefix (hk : k ≤ n+1) (A R : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ‖A.det‖ = 1) (hr : ‖R.det‖ = 1) (L : ℝ)
    (hl : ‖(R*A) 0 0‖^2 + ‖(R*A) 0 1‖^2 = exp (2*L)) :
    let Q := form (blocks J (mainBlock n A))
    let T := mark J hk R
    (T * Q⁻¹ * Tᴴ).det ≠ 0 ∧ prefixLog T Q = gsPrefix hk L := by
  have hd : ‖(R*A).det‖ = 1 := by rw [det_mul,norm_mul,ha,hr,one_mul]
  have hm : restrict hk (rho n R) * mainBlock n A = restrict hk (mainBlock n (R*A)) := by
    rw [← main_right]
    ext i j
    simp only [restrict,Matrix.mul_apply,submatrix_apply,id_eq]
  have h := norm_gram hk _ hd L hl
  dsimp only [mark,prefixLog] at h ⊢
  rw [row_gram J _ (main_ne n _ ha),hm]
  refine ⟨norm_pos_iff.mp (h.symm ▸ exp_pos _),?_⟩
  rw [h,Real.log_exp]
  ring

end
end Erdos137.Scalar.Frame
