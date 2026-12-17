import ScalarBasisBound
import ScalarFrameReverse
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace Erdos137.Scalar.Frame.Reverse
open Finset Matrix Module InnerProductSpace
open scoped Classical
noncomputable section
variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

theorem gram_diag (b : Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    b.repr (gramSchmidt ℂ b i) i = 1 := by
  have he := congrArg (b.coord i) (gramSchmidt_def'' ℂ b i)
  rw [map_add,map_sum,sum_eq_zero] at he
  · simpa [Basis.coord_apply] using he.symm
  intro j hj
  rw [map_smul,Basis.coord_apply,gramSchmidt_triangular (mem_Iio.mp hj) b,smul_zero]

theorem triangular_basis (M : Sq) (hm : M.det ≠ 0) :
    ∃ (A U : Sq) (ν : Fin n → ℝ),
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧ (∀ i, 0 < ν i) ∧
      (∀ i j, (A*M) i j = (ν i:ℂ) * U i j) ∧ U*Uᴴ = 1 ∧ (∀ i j, ‖U i j‖ ≤ 1) := by
  let b := (Pi.basisFun ℂ (Fin n)).map (normEquiv M hm)
  let g := gramSchmidt ℂ b
  let u := gramSchmidtNormed ℂ b
  let ν i := ‖g i‖
  let A : Sq := Matrix.of fun i j => b.repr (g i) j
  let U : Sq := Matrix.of fun i j => u i j
  have hp (i) : 0 < ν i := norm_pos_iff.mpr (gramSchmidt_ne_zero i b.linearIndependent)
  refine ⟨A,U,ν,fun i j hij => gramSchmidt_triangular (show i < j from hij) b,
    gram_diag b,hp,?_,?_,?_⟩
  · intro i j
    have h₁ : A i ᵥ* M = ⇑(g i) := by
      have he : normEquiv M hm (A i) = g i := by
        have hh : A i = (normEquiv M hm).symm (g i) := by
          ext k
          simp [A,b]
        rw [hh,LinearEquiv.apply_symm_apply]
      exact congrArg (fun z : EuclideanSpace ℂ (Fin n) => ⇑z) he
    change (A i ᵥ* M) j = _ * ((ν i:ℂ)⁻¹ * g i j)
    rw [h₁,mul_inv_cancel_left₀ (show (ν i:ℂ) ≠ 0 by exact_mod_cast (hp i).ne')]
  · have ho : Orthonormal ℂ u := gramSchmidtNormed_orthonormal b.linearIndependent
    ext i j
    simp only [Matrix.mul_apply,Matrix.one_apply,eq_comm (a:=i) (b:=j)]
    have h := orthonormal_iff_ite.mp ho j i
    simp only [PiLp.inner_apply,RCLike.inner_apply,conjTranspose_apply,RCLike.star_def] at h ⊢
    exact h
  intro i j
  exact (PiLp.norm_apply_le (u i) j).trans_eq (gramSchmidtNormed_unit_length i b.linearIndependent)

theorem lower_scale (M A U : Sq) (ν : Fin n → ℝ) (hm : M.det ≠ 0)
    (hd : ∀ i, A i i = 1) (hp : ∀ i, 0 < ν i)
    (he : ∀ i j, (A*M) i j = (ν i:ℂ)*U i j) (hu : ∀ i j, ‖U i j‖ ≤ 1)
    {C : ℝ} (_hc : 0 ≤ C) (hb : ∀ i j, ‖M⁻¹ i j‖ ≤ C) (i : Fin n) :
    1 ≤ n * (ν i * C) := by
  have h : (A*M*M⁻¹) i i = 1 := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm),Matrix.mul_one,hd]
  rw [Matrix.mul_apply] at h
  have hs (k : Fin n) : ‖(A*M) i k * M⁻¹ k i‖ ≤ ν i * C := by
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp i)]
    exact mul_le_mul (mul_le_of_le_one_right (hp i).le (hu i k)) (hb k i)
      (norm_nonneg _) (hp i).le
  simpa [h] using (norm_sum_le _ _).trans (sum_le_sum (s:=univ) fun k _ => hs k)

end
end Erdos137.Scalar.Frame.Reverse
