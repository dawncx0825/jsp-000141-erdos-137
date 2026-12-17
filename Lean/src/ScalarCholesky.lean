import ScalarFrame
import Mathlib.Tactic.FinCases

namespace Erdos137.Scalar.Frame
open Matrix Real
open scoped Classical ComplexConjugate
noncomputable section

def triangular (a c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a,0;c,a⁻¹]

theorem det_form (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ‖A.det‖ = 1) :
    (A*Aᴴ).det = 1 := by
  rw [det_mul,det_conjTranspose,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
  simp

theorem cholesky (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : ‖A.det‖ = 1) (L : ℝ)
    (h : ‖A 0 0‖^2 + ‖A 0 1‖^2 = exp (2*L)) :
    ∃ c, let B := triangular (exp L) c
         A * Aᴴ = B * Bᴴ := by
  let H := A*Aᴴ
  let a : ℂ := exp L
  have hn : a ≠ 0 := by simp [a]
  have hs : star a = a := by simp only [a,Complex.star_def,Complex.conj_ofReal]
  have ht : H 0 0 = a*a := by
    have hu := congrArg Complex.ofReal h
    rw [two_mul,Real.exp_add] at hu
    rw [show H = A*Aᴴ from rfl,Matrix.mul_apply,Fin.sum_univ_two]
    simpa [a,Complex.mul_conj,Complex.normSq_eq_norm_sq] using hu
  have hc : star (H 1 0) = H 0 1 := (isHermitian_mul_conjTranspose_self A).apply 0 1
  have hd : H 0 0 * H 1 1 - H 0 1 * H 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact det_form A ha
  rw [ht] at hd
  refine ⟨H 1 0/a,?_⟩
  change H = triangular a (H 1 0/a) * (triangular a (H 1 0/a))ᴴ
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change H 0 0 = a * star a + 0 * star (0:ℂ)
    rw [ht,hs,zero_mul,add_zero]
  · change H 0 1 = a*star (H 1 0 / a) + 0*star a⁻¹
    rw [zero_mul,add_zero,star_div₀,hs,hc]
    field_simp
  · change H 1 0 = H 1 0/a * star a + a⁻¹ * star (0:ℂ)
    rw [star_zero,mul_zero,add_zero,hs]
    field_simp
  · change H 1 1 = H 1 0/a*star (H 1 0/a)+a⁻¹*star a⁻¹
    rw [star_div₀,star_inv₀,hc,hs]
    field_simp
    linear_combination hd

end
end Erdos137.Scalar.Frame
