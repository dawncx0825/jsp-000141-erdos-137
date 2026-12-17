import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ComputeDegree

namespace Erdos364.CoverField
open Polynomial
noncomputable section

/-- The symmetric divided difference (a¹²-b¹²)/(a-b) in the sum and product. -/
def trace12 {R : Type*} [CommRing R] (s p : R) : R :=
  s * (s^2-p) * (s^2-3*p) * ((s^2-2*p)^3-3*p^2*(s^2-2*p))

lemma trace12_id {R : Type*} [CommRing R] (a b : R) :
    (a-b)*trace12 (a+b) (a*b) = a^12-b^12 := by unfold trace12; ring

def pointPolynomial {F : Type*} [Field F] (r : F) (n : ℕ) : F[X] :=
  trace12 (2*X-C r) (X^2-C r*X+1) - C (2*(n:F))*(X^2-C r*X+1)^6

lemma pointPolynomial_degree {F : Type*} [Field F] [CharZero F] (r : F) {n : ℕ}
    (hn : 0 < n) : (pointPolynomial r n).natDegree = 12 := by
  have ht : (trace12 (2*X-C r) (X^2-C r*X+1)).natDegree ≤ 11 := by
    unfold trace12
    compute_degree
  have hp : (C (2*(n:F))*(X^2-C r*X+1)^6).natDegree = 12 := by
    rw [natDegree_C_mul (show 2*(n:F) ≠ 0 by exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne')),natDegree_pow]
    have h : (X^2-C r*X+1).natDegree = 2 := by compute_degree!
    rw [h]
  rw [pointPolynomial,natDegree_sub_eq_right_of_natDegree_lt (by omega :
    (trace12 (2*X-C r) (X^2-C r*X+1)).natDegree <
      (C (2*(n:F))*(X^2-C r*X+1)^6).natDegree),hp]

end
end Erdos364.CoverField
