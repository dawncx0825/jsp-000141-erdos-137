import UpOrthoBound
import ScalarFramePlaces
import ScalarFrameRound
namespace Erdos137.Calibration
open Finset NumberField Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Reverse Erdos137.Price
open scoped Classical ComplexConjugate
noncomputable section
variable {n : ℕ}
  (M : Matrix (Fin n) (Fin n) ℂ)

def lengthRow (i : Fin n) := Real.exp
  (logNorm (Reverse.front M (i.val+1)) - logNorm (Reverse.front M i.val))

theorem row_of_factor {ν : Fin n → ℝ} (hp : ∀ a, 0 < ν a)
    (hv : ∀ l, logNorm (Reverse.front M l) = ∑ x : Before n l, Real.log (ν x.val)) :
    lengthRow M = ν := by
  have hh (l : ℕ) : logNorm (Reverse.front M l) =
      ∑ a : Fin n, if a.val < l then Real.log (ν a) else 0 := by
    rw [hv,← sum_filter]
    exact (sum_subtype (p:=fun a : Fin n => a.val < l)
      (univ.filter fun a => a.val < l) (by simp) (fun a => Real.log (ν a))).symm
  funext a
  rw [lengthRow,hh,hh,← sum_sub_distrib,sum_eq_single_of_mem a (mem_univ _)]
  · simp [Real.exp_log (hp a)]
  intro b _ hb
  have : (b.val < a.val+1) = (b.val < a.val) := by simp only [eq_iff_iff]; omega
  simp only [this,sub_self]

theorem orthogonal_factor (h : M.det ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧
      (∀ i, (∑ j, ‖(A*M) i j‖^2) = lengthRow M i ^ 2) ∧
      (∀ i, lengthRow M i ^ 2 ≤ ∑ j, ‖M i j‖^2) := by
  obtain ⟨A,U,ν,ht,hd,hp,he,hu,_⟩ := triangular_basis M h
  rw [row_of_factor M hp (front_volume A M U ν ht hd hp he hu)]
  refine ⟨A,ht,hd,fun i => ?_, residual_min ht hd hp he hu⟩
  simp only [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum,
    row_sq U hu,mul_one]

theorem row_min (h : M.det ≠ 0) (i : Fin n) :
    lengthRow M i ^ 2 ≤ ∑ j, ‖M i j‖^2 :=
  (orthogonal_factor M h).choose_spec.2.2.2 i

theorem star_length : lengthRow (M.map (starRingEnd ℂ)) = lengthRow M := by
  have hs (l : ℕ) : logNorm (Reverse.front (M.map (starRingEnd ℂ)) l) =
      logNorm (Reverse.front M l) := Polar.norm_star (Reverse.front M l)
  funext i
  rw [lengthRow,hs,hs,lengthRow]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.orthogonal_factor
#print axioms Erdos137.Calibration.star_length
