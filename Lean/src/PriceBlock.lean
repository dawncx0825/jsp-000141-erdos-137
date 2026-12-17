import PriceVol

namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Finset
open scoped Classical
noncomputable section
variable {E I J K : Type} [Field E]
section
variable [LinearOrder I] [Fintype I] {A B : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

theorem family (X : ∀ i, Matrix (A i) (B i) E) (x : I → E) (h : ∀ i, Vol (X i) (x i)) :
    Vol (Matrix.blockDiagonal' X) (∏ i, x i) := by
  choose e he using h
  let f := Equiv.sigmaCongrRight e
  let Y := fun i => (X i).submatrix (e i) id
  have hf : (Matrix.blockDiagonal' X).submatrix f id = Matrix.blockDiagonal' Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change Matrix.blockDiagonal' X ⟨i,e i a⟩ ⟨j,b⟩ = Matrix.blockDiagonal' Y ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j
    · subst j; rw [blockDiagonal'_apply_eq,blockDiagonal'_apply_eq]; rfl
    · rw [blockDiagonal'_apply_ne _ _ _ h,blockDiagonal'_apply_ne _ _ _ h]
  refine ⟨f,?_⟩
  rw [hf,sigma_blocks_det,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact prod_eq_one fun i _ => he i
end

variable [Fintype I] [Fintype J] [DecidableEq J] {X : Matrix I J E} {x : E}

theorem inverse (h : Vol X x) [DecidableEq I] :
    ∃ Y : Matrix J I E, X*Y = 1 ∧ Y*X = 1 := by
  obtain ⟨e,he⟩ := h
  let M := X.submatrix e id
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h =>
    right_ne_zero_of_mul_eq_one he (by rw [h];simp)
  refine ⟨M⁻¹.submatrix id e.symm,?_,?_⟩
  · have h0 := congrArg (fun A : Matrix J J E => A.submatrix e.symm e.symm)
      (Matrix.mul_nonsing_inv M hm)
    rw [← submatrix_mul_equiv _ _ _ (Equiv.refl J) _,Matrix.submatrix_one_equiv] at h0
    simpa [M,submatrix_submatrix] using h0
  · rw [show (M⁻¹.submatrix id e.symm) * X = ((M⁻¹.submatrix id e.symm) * X).submatrix id id from rfl,← submatrix_mul_equiv _ _ _ e _]
    have heq : (M⁻¹.submatrix id e.symm).submatrix id e = M⁻¹ := by ext; simp
    rw [heq]
    exact Matrix.nonsing_inv_mul M hm

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.family
