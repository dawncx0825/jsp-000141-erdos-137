import ScalarUnitary
import ScalarCholesky

/- Descending monomial order. Restricting to the first k rows
of an upper triangular substitution sees only the last k columns.
The restricted Gram determinant is a product of squared lengths. -/
namespace Erdos137.Scalar.Frame
open Finset Matrix Real
open scoped Classical ComplexConjugate
noncomputable section

variable {n k : ℕ}
def desc (hk : k ≤ n+1) (i : Fin k) : Fin (n+1) := ⟨n-i.val,by omega⟩

theorem desc_inj (hk : k ≤ n+1) : Function.Injective (desc hk) := by
  intro i j he
  have hh : n-i.val = n-j.val := congrArg Fin.val he
  exact Fin.ext (by omega)

theorem desc_out (hk : k ≤ n+1) (i : Fin k) (j : Fin (n+1))
    (hj : j ∉ (univ.image (desc hk))) : j < desc hk i := by
  change j.val < n-i.val
  by_contra h
  let l : Fin k := ⟨n-j.val,by omega⟩
  apply hj
  exact mem_image.mpr ⟨l,mem_univ _,Fin.ext (show n-(n-j.val)=j.val by omega)⟩

def restrict (hk : k ≤ n+1) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :=
  B.submatrix (desc hk) id

theorem restrict_gram (hk : k ≤ n+1) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    restrict hk B * (restrict hk B)ᴴ = (B*Bᴴ).submatrix (desc hk) (desc hk) := by
  ext i j
  simp only [restrict,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq]

theorem minor_eq (hk : k ≤ n+1) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : B.IsUpperTriangular) :
    restrict hk B * (restrict hk B)ᴴ =
      B.submatrix (desc hk) (desc hk) * (B.submatrix (desc hk) (desc hk))ᴴ := by
  ext i l
  simp only [restrict,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq]
  rw [← sum_subset (subset_univ (univ.image (desc hk))) (fun j _ hj => by
    exact mul_eq_zero_of_left (h (desc_out hk i j hj)) _),sum_image (desc_inj hk).injOn]

theorem tri_det (hk : k ≤ n+1) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : B.IsUpperTriangular) :
    (B.submatrix (desc hk) (desc hk)).det = ∏ i, B (desc hk i) (desc hk i) := by
  apply det_of_isLowerTriangular
  intro i j hij
  change i.val < j.val at hij
  exact h (show (desc hk j).val < (desc hk i).val from show n-j.val < n-i.val by omega)

theorem tri_upper (n : ℕ) (a c : ℂ) :
    (mainBlock n (triangular a c)).IsUpperTriangular := by
  intro i j hj
  rw [mainBlock,mul_diagonal]
  exact mul_eq_zero_of_left (entry_tri _ _ _ _ _ _ hj) _

theorem tri_norm (n : ℕ) (L : ℝ) (c : ℂ) (i : Fin (n+1)) :
    ‖mainBlock n (triangular (exp L) c) i i‖ = exp (gs n L i.val) := by
  rw [mainBlock,mul_diagonal]
  have he : rho n (triangular (exp L) c) i i =
      (exp L:ℂ)^i.val * ((exp L:ℂ)⁻¹)^(n-i.val) := entry_diag n i.val _ _ _
  rw [he,norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_of_nonneg (exp_pos _).le,← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,gs,Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  congr 1
  ring

end
end Erdos137.Scalar.Frame
