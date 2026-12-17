import ScalarFrame
import ScalarDet
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace Erdos137.Scalar.Frame
open Erdos137.Relative NumberField Finset Matrix Real
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

def mainBlock (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :=
  rho n A * diagonal (fun i : Fin (n+1) => (exp (logBinom n i.val) : ℂ))

theorem main_det (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ‖A.det‖ = 1) :
    ‖(mainBlock n A).det‖ = exp (gram n) := by
  rw [mainBlock,det_mul,rho_det,norm_mul,norm_pow,ha,one_pow,one_mul,det_diagonal,
    norm_prod,gram,← Fin.sum_univ_eq_sum_range (logBinom n),Real.exp_sum]
  exact prod_congr rfl fun i _ => Complex.norm_of_nonneg (exp_pos _).le

theorem main_ne (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ‖A.det‖ = 1) :
    (mainBlock n A).det ≠ 0 := norm_pos_iff.mp ((main_det n A ha).symm ▸ exp_pos _)

variable {I N : Type} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
  (J : Type) [Fintype J] [DecidableEq J]

def blocks (B : Matrix N N ℂ) : Matrix (N ⊕ J) (N ⊕ J) ℂ := fromBlocks B 0 0 1

theorem blocks_det (B : Matrix N N ℂ) (hb : B.det ≠ 0) : (blocks J B).det ≠ 0 := by
  rw [blocks,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact hb

def embedMain (R : Matrix I N ℂ) : Matrix I (N ⊕ J) ℂ := fromCols R 0

omit [Fintype I] [DecidableEq I] in
theorem row_gram (B : Matrix N N ℂ) (hb : B.det ≠ 0) (R : Matrix I N ℂ) :
    embedMain J R * (form (blocks J B))⁻¹ * (embedMain J R)ᴴ = (R*B)*(R*B)ᴴ := by
  rw [form_inv _ (blocks_det J B hb),← Matrix.mul_assoc,Matrix.mul_assoc _ (blocks J B)ᴴ,
    ← conjTranspose_mul]
  simp only [embedMain,blocks,fromCols_mul_fromBlocks,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]

def unitRow (N : Type) (j : J) : Matrix (Fin 1) (N ⊕ J) ℂ :=
  fromCols 0 (Matrix.of fun _ i => if i=j then 1 else 0)

theorem unit_gram (B : Matrix N N ℂ) (hb : B.det ≠ 0) (j : J) :
    unitRow J N j * (form (blocks J B))⁻¹ * (unitRow J N j)ᴴ = 1 := by
  rw [form_inv _ (blocks_det J B hb),← Matrix.mul_assoc,Matrix.mul_assoc _ (blocks J B)ᴴ,
    ← conjTranspose_mul]
  simp only [unitRow,blocks,fromCols_mul_fromBlocks,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,Matrix.mul_one,conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows,zero_add]
  ext i l
  simp [Matrix.mul_apply,Matrix.one_apply,Subsingleton.elim i l]

theorem main_gram (B : Matrix N N ℂ) (hb : B.det ≠ 0) :
    (embedMain J (1 : Matrix N N ℂ) * (form (blocks J B))⁻¹ *
      (embedMain J (1 : Matrix N N ℂ))ᴴ).det ≠ 0 ∧
    prefixLog (embedMain J (1 : Matrix N N ℂ)) (form (blocks J B)) = log ‖B.det‖ := by
  rw [prefixLog,row_gram J B hb,Matrix.one_mul,det_mul,det_conjTranspose]
  refine ⟨mul_ne_zero hb (by simpa using hb),?_⟩
  rw [norm_mul,norm_star,← pow_two,Real.log_pow]
  push_cast
  ring

theorem unit_prefix (B : Matrix N N ℂ) (hb : B.det ≠ 0) (j : J) :
    (unitRow J N j * (form (blocks J B))⁻¹ * (unitRow J N j)ᴴ).det ≠ 0 ∧
    prefixLog (unitRow J N j) (form (blocks J B)) = 0 := by
  simp [prefixLog,unit_gram J B hb]

end
end Erdos137.Scalar.Frame
