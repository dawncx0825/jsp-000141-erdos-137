import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos364.Directions
open Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

def sixth (t h w : R) : R :=
  t^5*w + 15*h*t^4*w^2 + 120*h^2*t^3*w^3 + 540*h^3*t^2*w^4 +
    1296*h^4*t*w^5 + 1296*h^5*w^6

theorem sixth_eq (t h w : R) :
    (t+6*h*w)^6 = t^6 + 36*h*sixth t h w := by
  unfold sixth; ring

/-- An integral polynomial for the displacement from the target, with
n=36h and w=(z-t)/(6h). No division occurs in its coefficients. -/
def scaled (t h I : R) : R[X] :=
  let Q := sixth (C t) (C h) X
  C t^6*Q + 18*C h*Q^2 - C I*(C t+6*C h*X)^6

theorem scaled_eq (t h I : R) :
    C (72*h)*scaled t h I =
      (C t+6*C h*X)^12 - C t^12 - C (72*h*I)*(C t+6*C h*X)^6 := by
  let y := C t+6*C h*X
  let q := sixth (C t) (C h) X
  have h6 : y^6 = C t^6 + 36*C h*q := sixth_eq _ _ _
  change C (72*h)*(C t^6*q+18*C h*q^2-C I*y^6) =
    y^12 - C t^12 - C (72*h*I)*y^6
  rw [map_mul,map_mul]
  have h72 : C (72:R) = (72:R[X]) := by
    simpa using (map_natCast (C : R →+* R[X]) 72)
  rw [map_mul,h72]
  linear_combination -(y^6+C t^6+36*C h*q)*h6

variable {K : Type*} [Field K] [CharZero K]

theorem scaled_root {t h I z w : K} (ht : t^12 = 1) (hh : h ≠ 0)
    (he : z^12-1 = 72*h*I*z^6) (hw : t+6*h*w = z) :
    eval w (scaled t h I) = 0 := by
  have h1 := congrArg (eval w) (scaled_eq t h I)
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_ofNat,
    hw, ht, he, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hh)

theorem scaled_derivative {t h I z w : K} (hh : h ≠ 0)
    (hw : t+6*h*w = z) :
    eval w (derivative (scaled t h I)) = z^5*(z^6-I*(36*h)) := by
  have h1 := congrArg (eval w) (congrArg derivative (scaled_eq t h I))
  rw [derivative_C_mul,derivative_sub,derivative_sub,derivative_C_mul,
    derivative_pow,derivative_pow,derivative_pow,derivative_C] at h1
  have hder : derivative (C t+6*C h*X) = 6*C h := by
    rw [derivative_add,derivative_C,derivative_mul,derivative_X,derivative_mul,derivative_C]
    simp
  rw [hder] at h1
  simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_add,eval_X,eval_ofNat,
    eval_zero,hw] at h1
  apply mul_left_cancel₀ (show 72*h ≠ 0 by exact mul_ne_zero (by norm_num) hh)
  linear_combination h1

end
end Erdos364.Directions
