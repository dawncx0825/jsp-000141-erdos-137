import ScalarFrameSpans
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block

namespace Erdos137.Calibration
open Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
   (R : Matrix (Fin n) (Fin n) F) (j : Fin n)

def nullRows := LinearMap.ker (Matrix.mulVecLin Rᵀ)

theorem null_iff (v : Fin n → F) : v ∈ nullRows R ↔ v ᵥ* R = 0 := by
  rw [nullRows,LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_transpose]

theorem null_last (hl : R.IsLowerTriangular) (a : Fin n → F)
    (ha : a ∈ nullRows R) (hne : a j ≠ 0) (ht : ∀ i, j < i → a i = 0) :
    R j j = 0 := by
  have h := congrFun ((null_iff R a).mp ha) j
  rw [vecMul,dotProduct,sum_eq_single_of_mem j (mem_univ _)] at h
  · exact (mul_eq_zero.mp h).resolve_left hne
  intro i _ hi
  rcases lt_or_gt_of_ne hi with e|e
  · exact mul_eq_zero_of_right _ (hl e)
  exact mul_eq_zero_of_left (ht i e) _

theorem null_pivot (hl : R.IsLowerTriangular) (hd : ∀ i, R i i = 0 ↔ i = j)
    (l : Fin n) : pivot (nullRows R) l ↔ l = j := by
  constructor
  · rintro ⟨v,hv,h₁,h₂⟩
    exact (hd l).mp (null_last R l hl v hv (by simp [h₁]) (fun i hi => h₂ i hi))
  rintro rfl
  have hzero : R.det = 0 := by
    rw [Matrix.det_of_isLowerTriangular R hl]
    exact prod_eq_zero (mem_univ l) ((hd l).mpr rfl)
  obtain ⟨v,hv,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  let U := univ.filter (fun i => v i ≠ 0)
  have hU : U.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := U.max' hU
  have h₁ := (mem_filter.mp (U.max'_mem hU)).2
  have h₂ (i) (hi : a < i) : v i = 0 := by
    by_contra hn
    exact hi.not_ge (le_max' U i (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hm := (null_iff R v).mpr h
  have ha : a = l := (hd a).mp (null_last R a hl v hm h₁ h₂)
  rw [← ha]
  exact ⟨(v a)⁻¹ • v,Submodule.smul_mem _ _ hm,inv_mul_cancel₀ h₁,
    fun i hi => by simp [h₂ i (show a < i from hi)]⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.null_pivot
