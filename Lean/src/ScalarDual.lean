import ScalarDet

/- Reciprocity of the integral substitution matrices. The last
row of rho applied to (X,1) A gives the coefficient identity over
arbitrary commutative rings, with no divisions by binomial factors. -/
namespace Erdos137.Scalar.Frame
open Matrix Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R]

theorem rho_last (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (j : Fin (n+1)) :
    rho n A (Fin.last n) j = (n.choose j.val:R)*(A 0 0)^j.val*(A 0 1)^(n-j.val) := by
  change (((C (A 0 0)*X+C (A 0 1))^n *
      (C (A 1 0)*X+C (A 1 1))^(n-n)).coeff j.val) = _
  rw [Nat.sub_self,pow_zero,mul_one,add_pow,finsetSum_coeff,sum_eq_single j.val]
  · rw [mul_pow,mul_right_comm (C (A 0 0)^j.val) _ (C (A 0 1)^(n-j.val)),← map_pow,
      ← map_pow,← map_mul,coeff_mul_natCast,coeff_C_mul_X_pow,ite_eq_left rfl]
    ring
  · intro i _ hi
    rw [mul_pow,mul_right_comm (C (A 0 0)^i) _ (C (A 0 1)^(n-i)),← map_pow,← map_pow,
      ← map_mul,coeff_mul_natCast,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi),zero_mul]
  · exact fun h => False.elim (h (mem_range.mpr j.isLt))

theorem reciprocity (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n+1)) :
    (n.choose i.val:R) * rho n A i j = (n.choose j.val:R) * rho n Aᵀ j i := by
  let B : Matrix (Fin 2) (Fin 2) R[X] := !![X,1;0,0]
  have he := congrFun (congrFun (rho_mul n B (C.mapMatrix A)) (Fin.last n)) j
  rw [rho_last,← rho_map] at he
  have h₁ (l : Fin 2) : (B * C.mapMatrix A) 0 l = C (A 0 l)*X + C (A 1 l) := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change X * C (A 0 l) + 1*C (A 1 l) = _
    rw [one_mul,mul_comm]
  rw [h₁,h₁,Matrix.mul_apply] at he
  have h₂ := congrArg (fun f : R[X] => f.coeff i.val) he.symm
  rw [finsetSum_coeff,sum_eq_single i,← map_natCast (C : R →+* R[X]),mul_assoc,coeff_C_mul] at h₂
  · refine Eq.trans ?_ h₂
    simp only [rho_last,show B 0 0 = X from rfl,show B 0 1 = 1 from rfl,one_pow,mul_one,
      RingHom.mapMatrix_apply,Matrix.map_apply,coeff_mul_C,← map_natCast (C : R →+* R[X]),coeff_C_mul_X_pow,ite_true]
  · intro l _ hl
    have hi : i.val ≠ l.val := fun h => hl (Fin.ext h.symm)
    simp only [rho_last,show B 0 0 = X from rfl,show B 0 1 = 1 from rfl,one_pow,mul_one,
      RingHom.mapMatrix_apply,Matrix.map_apply,coeff_mul_C,← map_natCast (C : R →+* R[X]),coeff_C_mul_X_pow,
      ite_eq_right hi,zero_mul]
  · simp

end
end Erdos137.Scalar.Frame
