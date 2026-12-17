import ScalarMainBlock
import ScalarDual

namespace Erdos137.Scalar.Frame
open Finset Matrix Real
open scoped Classical ComplexConjugate
noncomputable section

def weight (n : ℕ) := diagonal (fun i : Fin (n+1) => (n.choose i.val:ℂ)⁻¹)

theorem weight_sqrt (n : ℕ) (i : Fin (n+1)) :
    (exp (logBinom n i.val):ℂ) * exp (logBinom n i.val) = (n.choose i.val:ℂ)⁻¹ := by
  have hp : 0 < (n.choose i.val:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  rw [← Complex.ofReal_mul,← Real.exp_add,logBinom,
    show -log (n.choose i.val:ℝ)/2 + -log (n.choose i.val:ℝ)/2 = -log (n.choose i.val:ℝ) by ring,
    Real.exp_neg,Real.exp_log hp]
  simp

theorem adjoint (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    weight n * (rho n A)ᴴ = rho n Aᴴ * weight n := by
  ext i j
  have hi : (n.choose i.val:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
  have hj : (n.choose j.val:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  have h := reciprocity n Aᴴ i j
  have hc : rho n Aᴴᵀ j i = star (rho n A j i) := by
    exact (entry_map n j.val i.val (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (starRingEnd ℂ)).symm
  rw [hc] at h
  rw [weight,diagonal_mul,mul_diagonal,conjTranspose_apply]
  field_simp
  linear_combination -h

theorem main_form (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    mainBlock n A * (mainBlock n A)ᴴ = rho n (A * Aᴴ) * weight n := by
  let D := diagonal (fun i : Fin (n+1) => (exp (logBinom n i.val):ℂ))
  have he : D * Dᴴ = weight n := by
    have hd : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst j
        rw [conjTranspose_apply]
        simp only [D,diagonal_apply_eq,Complex.star_def,Complex.conj_ofReal]
      · simp [D,hij,Ne.symm hij]
    rw [hd]
    unfold D weight
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext (weight_sqrt n))
  change (rho n A * D)*(rho n A * D)ᴴ = _
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc D,he,adjoint,
    rho_mul,Matrix.mul_assoc]

theorem main_right (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    rho n A * mainBlock n B = mainBlock n (A*B) := by
  rw [mainBlock,mainBlock,rho_mul,Matrix.mul_assoc]

end
end Erdos137.Scalar.Frame
