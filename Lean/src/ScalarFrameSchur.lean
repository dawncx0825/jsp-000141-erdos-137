import ScalarFrameGlobal
import UpSequence
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Erdos137.Scalar.Frame
open Matrix NumberField Finset Erdos137.Relative Erdos137.Up
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {I N M : Type} [Fintype I] [Fintype M] [Fintype N]
  [DecidableEq I] [DecidableEq N] [DecidableEq M]

def diffRows (R : Matrix I N ℂ) : Matrix I (I ⊕ N) ℂ := fromCols 1 (-R)
def testingRows (R : Matrix I N ℂ) (U : Matrix M N ℂ) : Matrix (I ⊕ M) (I ⊕ N) ℂ :=
  fromRows (diffRows R) (fromCols 0 U)

omit [DecidableEq N] in
theorem plus_unit (R : Matrix I N ℂ) : IsUnit (1 + R*Rᴴ) :=
  (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose R)).isUnit

theorem graph_inv (R : Matrix I N ℂ) [Invertible (1+R*Rᴴ)] :
    1 - Rᴴ * (⅟(1 + R*Rᴴ)) * R = (1 + Rᴴ*R)⁻¹ := by
  have hx : (1 + Rᴴ*R)*Rᴴ = Rᴴ*(1+R*Rᴴ) := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_assoc]
  have hy : (1+Rᴴ*R)*(1-Rᴴ*⅟(1+R*Rᴴ)*R) = 1 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,hx,
      Matrix.mul_assoc Rᴴ (1+R*Rᴴ),mul_invOf_self,Matrix.mul_one,add_sub_cancel_right]
  exact (Matrix.inv_eq_right_inv hy).symm

theorem test_det (R : Matrix I N ℂ) (U : Matrix M N ℂ) :
    (testingRows R U * (testingRows R U)ᴴ).det =
      (1 + R*Rᴴ).det * (U*(1+Rᴴ*R)⁻¹*Uᴴ).det := by
  let B := diffRows R
  let C : Matrix M (I ⊕ N) ℂ := fromCols 0 U
  have h : testingRows R U * (testingRows R U)ᴴ =
      fromBlocks (B*Bᴴ) (B*Cᴴ) (C*Bᴴ) (C*Cᴴ) := by
    ext i j
    cases i <;> cases j <;> rfl
  let _ : Invertible (1 + R*Rᴴ) := (plus_unit R).invertible
  rw [h]
  simp only [B,C,diffRows,conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows,conjTranspose_neg,conjTranspose_zero,conjTranspose_one,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,Matrix.one_mul,neg_neg,
    Matrix.neg_mul,Matrix.mul_neg]
  rw [det_fromBlocks₁₁,← graph_inv R]
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,Matrix.mul_assoc]

def logNorm (U : Matrix M N ℂ) := Real.log ‖(U*Uᴴ).det‖ / 2

theorem test_log (R : Matrix I N ℂ) (U : Matrix M N ℂ)
    (hU : (U*(1+Rᴴ*R)⁻¹*Uᴴ).det ≠ 0) :
    logNorm (testingRows R U) = logNorm (diffRows R) + prefixLog U (1+Rᴴ*R) := by
  have he : diffRows R * (diffRows R)ᴴ = 1+R*Rᴴ := by
    simp [diffRows,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]
  have hr := (isUnit_iff_isUnit_det _).mp (plus_unit R)
  rw [logNorm,logNorm,prefixLog,test_det,he,norm_mul,Real.log_mul
    (norm_ne_zero_iff.mpr hr.ne_zero) (norm_ne_zero_iff.mpr hU),add_div]

omit [DecidableEq I] in
theorem test_ne (R : Matrix I N ℂ) (U : Matrix M N ℂ)
    (Q : Matrix N N ℂ) (h : (U*Q*Uᴴ).det ≠ 0) :
    (U*(1+Rᴴ*R)⁻¹*Uᴴ).det ≠ 0 := by
  have hu : Function.Injective U.vecMul := by
    intro x y he
    apply Matrix.vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    change x ᵥ* (U*Q*Uᴴ) = y ᵥ* (U*Q*Uᴴ)
    simp only [← vecMul_vecMul,he]
  have hp := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self R)
  exact ((isUnit_iff_isUnit_det _).mp (hp.inv.mul_mul_conjTranspose_same hu).isUnit).ne_zero

section Actual
variable {E : Type} [Field E] [NumberField E]
    (v : InfinitePlace E) (b : I → ℝ) (R : I → N → E) (z : I → ℕ)
    (A : N → N → 𝓞 E) (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j))

def weightedRows : Matrix (GraphIndex I N) N ℂ :=
  Matrix.of fun i j => (Real.exp (-(Sum.elim b (fun _ => 0) i)) : ℂ) *
    v.embedding (graphField R z A hi i j)

omit [Fintype I] [Fintype N] [DecidableEq I] [NumberField E] in
theorem weighted_split :
    weightedRows v b R z A hi =
    fromRows (Matrix.of (fun i j => (Real.exp (-b i):ℂ) * v.embedding ((z i:E)*R i j)))
      (fromRows (Matrix.of (fun i j => v.embedding (A i j))) (1 : Matrix N N ℂ)) := by
  ext i j
  rcases i with i | i | i
  · rfl
  · simp [weightedRows,graph_aux]
  by_cases h : j = i <;>
    simp [weightedRows,graph_identity,h,eq_comm]

theorem weighted_gram :
    1 + (weightedRows v b R z A hi)ᴴ * weightedRows v b R z A hi = rawGraph v b R z A := by
  rw [weighted_split,rawGraph]
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    conjTranspose_one,Matrix.mul_one]
  rw [show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.one_apply]
  split_ifs <;> ring

end Actual
end
end Erdos137.Scalar.Frame
