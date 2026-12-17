import ScalarFrameQuot

namespace Erdos137.Scalar.Frame.Reverse
open Finset Matrix
open scoped Classical
noncomputable section
variable {n : ℕ} (A M U : Matrix (Fin n) (Fin n) ℂ) (ν : Fin n → ℝ)
  (ht : A.IsLowerTriangular) (hd : ∀ i, A i i = 1) (hp : ∀ i, 0 < ν i)
  (he : ∀ i j, (A*M) i j = (ν i:ℂ)*U i j) (hu : U*Uᴴ = 1)

abbrev Before (n t : ℕ) := {i : Fin n // i.val < t}

def front (t : ℕ) := M.submatrix (fun i : Before n t => i.val) id

include ht he in
theorem front_row (t : ℕ) :
    let e := fun i : Before n t => i.val
    (A.submatrix e e) * front M t = diagonal (fun i => (ν (e i):ℂ)) * front U t := by
  intro e
  ext i j
  rw [diagonal_mul,front,front,submatrix_apply,id_eq,← he,Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_of_injective e Subtype.val_injective _ _ ?_ ?_
  · intro i' hi'
    have hn : t ≤ i'.val := le_of_not_gt fun h => hi' ⟨⟨i',h⟩,rfl⟩
    have h : e i < i' := show (e i).val < i'.val from lt_of_lt_of_le i.property hn
    rw [ht h,zero_mul]
  intro i'
  rfl

include ht hd hp he hu in
theorem front_volume (t : ℕ) :
    logNorm (front M t) = ∑ i : Before n t, Real.log (ν i.val) := by
  let e := fun i : Before n t => i.val
  let C := A.submatrix e e
  let D : Matrix (Before n t) (Before n t) ℂ := diagonal fun i => (ν (e i):ℂ)
  have hc : C.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C (by exact fun i j h => ht (show e i < e j from h))]
    simp [C,hd]
  have hd' : D.det ≠ 0 := by
    unfold D
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hp (e i)).ne'
  have hf : front U t * (front U t)ᴴ = 1 := by
    ext i j
    have hh := congrArg (fun R : Matrix (Fin n) (Fin n) ℂ => R i.val j.val) hu
    simpa [front,Matrix.mul_apply,Matrix.one_apply,Subtype.ext_iff] using hh
  have hne : (front M t * (front M t)ᴴ).det ≠ 0 := by
    have h : C * front M t = D * front U t := front_row A M U ν ht he t
    have hh := congrArg (fun R : Matrix (Before n t) (Fin n) ℂ => (R*Rᴴ).det) h
    simp only [conjTranspose_mul,Matrix.mul_assoc] at hh
    rw [← Matrix.mul_assoc (front M t),← Matrix.mul_assoc (front U t),hf,Matrix.one_mul,
      det_mul,det_mul,det_mul,det_conjTranspose,det_conjTranspose,hc,star_one,one_mul,mul_one] at hh
    rw [hh]
    exact mul_ne_zero hd' (star_ne_zero.mpr hd')
  have hs : (front U t * (front U t)ᴴ).det ≠ 0 := by simp [hf]
  have h₁ := log_left C (front M t) (by simp [hc]) hne
  have h₂ := log_left D (front U t) hd' hs
  rw [show C * front M t = D * front U t from front_row A M U ν ht he t,h₂,hc] at h₁
  have h₃ : logNorm (front U t) = 0 := by simp [logNorm,hf]
  rw [h₃,add_zero,norm_one,Real.log_one,zero_add] at h₁
  rw [← h₁]
  unfold D
  rw [det_diagonal,norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr
    (show (ν (e i):ℂ) ≠ 0 by exact_mod_cast (hp (e i)).ne'))]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp _),e]

end
end Erdos137.Scalar.Frame.Reverse
