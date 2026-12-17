import ScalarLayer
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic.Ring

/- Substitution in the ordinary monomial basis. All identities below
hold over arbitrary commutative rings, including finite thickenings. -/
namespace Erdos137.Scalar
open Matrix Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R]

def rho (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i l => entry n i.val l.val (A 0 0) (A 0 1) (A 1 0) (A 1 1)

private theorem line_degree (a b : R) : (C a*X+C b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))

private theorem line_power (a b : R) (n : ℕ) : ((C a*X+C b)^n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (line_degree a b)

private theorem eval_line (a b : R) (f g : R[X]) (n : ℕ) :
    MvPolynomial.eval₂Hom C ![f,g] (homogenize ((C a*X+C b)^n) n) =
      (C a*f+C b*g)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,homogenize_mul _ _ (line_power a b n) (line_degree a b),
      map_mul,ih,pow_succ]
    simp

theorem substitute (n i : ℕ) (hi : i ≤ n) (a b c d : R) (f g : R[X]) :
    (C a*f+C b*g)^i*(C c*f+C d*g)^(n-i) =
      ∑ l : Fin (n+1), C (entry n i l.val a b c d)*(f^l.val*g^(n-l.val)) := by
  rw [← eval_line,← eval_line,← map_mul,
    ← homogenize_mul _ _ (line_power a b i) (line_power c d (n-i)),
    Nat.add_sub_of_le hi,homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  simp [Finsupp.prod_fintype, Fin.prod_univ_two,entry]

theorem rho_mul (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    rho n (A*B) = rho n A * rho n B := by
  let f := C (B 0 0)*X + C (B 0 1)
  let g := C (B 1 0)*X + C (B 1 1)
  have he (i : Fin 2) :
      C ((A*B) i 0)*X + C ((A*B) i 1) = C (A i 0)*f+C (A i 1)*g := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,f,g]
    ring
  ext i l
  change (((C ((A*B) 0 0)*X + C ((A*B) 0 1))^i.val *
    (C ((A*B) 1 0)*X + C ((A*B) 1 1))^(n-i.val)).coeff l.val) = _
  rw [he,he,substitute _ _ (Nat.le_of_lt_succ i.isLt),finsetSum_coeff,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul]
  rfl

theorem rho_one (n : ℕ) :
    rho n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i l
  simp [rho,entry,Matrix.one_apply,coeff_X_pow,Fin.ext_iff,eq_comm]

theorem rho_inverse (n : ℕ) {A B : Matrix (Fin 2) (Fin 2) R} (h : A*B = 1) :
    rho n A * rho n B = 1 := by
  rw [← rho_mul,h,rho_one]

theorem rho_diagonal (n : ℕ) (a d : R) :
    rho n !![a,0;0,d] =
      Matrix.diagonal (fun i : Fin (n+1) => a^i.val*d^(n-i.val)) := by
  ext i l
  by_cases h : i = l
  · subst l
    rw [Matrix.diagonal_apply_eq]
    exact entry_diag _ _ _ _ _
  · rw [Matrix.diagonal_apply_ne _ h]
    have hl : i.val ≠ l.val := fun H => h (Fin.ext H)
    simp [rho,entry,mul_pow,← map_pow]
    rw [← map_mul,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hl)]

end
end Erdos137.Scalar
