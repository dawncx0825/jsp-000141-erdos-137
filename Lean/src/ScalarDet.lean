import ScalarRepresentation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FinCases

/- Determinant of the integral substitution representation. An indeterminate
in the top-left corner makes elimination valid even over rings with zero
divisors. Specialization gives the identity over the original ring. -/
namespace Erdos137.Scalar
open Matrix Polynomial Finset
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K]

theorem rho_map (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (θ : R →+* K) :
    θ.mapMatrix (rho n A) = rho n (θ.mapMatrix A) := by
  ext i j
  exact entry_map n _ _ _ _ _ _ θ

private theorem sum_exps (n : ℕ) :
    (∑ i : Fin (n+1), i.val) = n*(n+1)/2 ∧
    (∑ i : Fin (n+1), (n-i.val)) = n*(n+1)/2 := by
  have he : ∑ i ∈ range (n+1), i = n*(n+1)/2 := by
    rw [sum_range_id,Nat.add_sub_cancel,Nat.mul_comm]
  constructor
  · exact (Fin.sum_univ_eq_sum_range (fun i => i) (n+1)).trans he
  · rw [Fin.sum_univ_eq_sum_range (fun i => n-i)]
    simpa using (sum_range_reflect (fun i => i) (n+1)).trans he

private theorem rho_lower_det (n : ℕ) (a c d : R) :
    (rho n !![a,0;c,d]).det = a^(n*(n+1)/2)*d^(n*(n+1)/2) := by
  have ht : (rho n !![a,0;c,d]).IsUpperTriangular := by
    intro i l hl
    exact entry_tri n i.val l.val a c d hl
  rw [Matrix.det_of_isUpperTriangular ht]
  change (∏ i : Fin (n+1), entry n i.val i.val a 0 c d) = _
  simp_rw [entry_diag]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
    (sum_exps n).1,(sum_exps n).2]

private theorem rho_upper_det (n : ℕ) (b d : R) :
    (rho n !![1,b;0,d]).det = d^(n*(n+1)/2) := by
  have he (i l : Fin (n+1)) :
      rho n !![1,b;0,d] i l = b^(i.val-l.val)*i.val.choose l.val*d^(n-i.val) := by
    change entry n i.val l.val 1 b 0 d = _
    rw [entry,map_one,one_mul,map_zero,zero_mul,zero_add,← map_pow,coeff_mul_C,
      coeff_X_add_C_pow]
  have ht : (rho n !![1,b;0,d]).IsLowerTriangular := by
    intro i l hl
    rw [he,Nat.choose_eq_zero_of_lt (show i.val < l.val from hl),Nat.cast_zero,
      mul_zero,zero_mul]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp_rw [he,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul]
  rw [prod_pow_eq_pow_sum,(sum_exps n).2]

private theorem rho_det_regular (n : ℕ) (a b c d : R) (ha : IsRegular a) :
    (rho n !![a,b;c,d]).det = (a*d-b*c)^(n*(n+1)/2) := by
  have he : !![a,b;c,d] * !![1,-b;0,a] = !![a,0;c,a*d-b*c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have ht := congrArg (fun M => (rho n M).det) he
  rw [rho_mul,Matrix.det_mul,rho_upper_det,rho_lower_det,mul_comm (a^_)] at ht
  exact (ha.pow _).right ht

theorem rho_det (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    (rho n A).det = A.det^(n*(n+1)/2) := by
  let B : Matrix (Fin 2) (Fin 2) R[X] := !![X,C (A 0 1);C (A 1 0),C (A 1 1)]
  let θ := evalRingHom (A 0 0)
  have hb : θ.mapMatrix B = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [θ,B,RingHom.mapMatrix_apply]
  have he : (rho n B).det = B.det^(n*(n+1)/2) := by
    rw [Matrix.det_fin_two]
    exact rho_det_regular n X _ _ _ monic_X.isRegular
  have ht := congrArg θ he
  rw [RingHom.map_det,rho_map,map_pow,RingHom.map_det,hb] at ht
  exact ht

theorem rho_det_one (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (h : A.det = 1) :
    (rho n A).det = 1 := by rw [rho_det,h,one_pow]

end
end Erdos137.Scalar
