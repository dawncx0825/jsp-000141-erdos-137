import JSP300.CoverFieldPoint
import JSP300.CoverFieldPointPoly

namespace Erdos364.CoverField
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r ζ I z : K} {n : ℕ}

omit [NumberField K] in
private theorem clear_denominator (he : z^12-1=2*I*n*z^6) (b : K) :
    (-b*z)^12 - b^12 - I*(2*(n:K)*((-b*z)*b)^6) = 0 := by
  linear_combination b^12 * he

theorem coord_polynomial (hn : 1 < n) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) (hI : I = 2*ζ-r) :
    let q := (ζ*z+r-ζ)/(z+1)
    trace12 (2*q-r) (q^2-r*q+1) - 2*n*(q^2-r*q+1)^6 = 0 := by
  intro q
  let a := q-r+ζ
  let b := q-ζ
  have hs : a+b = 2*q-r := by unfold a b; ring
  have hp : a*b = q^2-r*q+1 := by unfold a b; linear_combination -hζ
  have hd : a-b = I := by unfold a b; linear_combination -hI
  have hx : a = -b*z := by
    unfold a b q
    linear_combination coord_eq hn hi he r ζ
  have hne : I ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  apply mul_left_cancel₀ hne
  rw [mul_zero,← hs,← hp,mul_sub,← hd,trace12_id,hd,hx]
  exact clear_denominator he b

omit [NumberField K] in
lemma point_aeval {F : Type*} [Field F] [Algebra F K] (a : F) (q : K) (n : ℕ) :
    let r := algebraMap F K a
    aeval q (pointPolynomial a n) =
      trace12 (2*q-r) (q^2-r*q+1) - 2*n*(q^2-r*q+1)^6 := by
  intro r
  have h2 : aeval q (2:F[X]) = (2:K) := by simpa using map_natCast (aeval q : F[X] →ₐ[F] K) 2
  have h3 : aeval q (3:F[X]) = (3:K) := by simpa using map_natCast (aeval q : F[X] →ₐ[F] K) 3
  have ha : algebraMap F K (2:F) = (2:K) := by simpa using map_natCast (algebraMap F K) 2
  simp only [r,pointPolynomial,trace12,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,
    map_one,h2,h3,ha,map_natCast]

theorem point_degree (hn : 1 < n) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) (hI : I = 2*ζ-r) :
    Module.finrank (base r) (point r ((ζ*z+r-ζ)/(z+1))) ≤ 12 := by
  let a : base r := ⟨r,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let q := (ζ*z+r-ζ)/(z+1)
  have hh : aeval q (pointPolynomial a n) = 0 := by
    have ha : algebraMap (base r) K a = r := rfl
    rw [point_aeval,ha]
    exact coord_polynomial hn hζ hi he hI
  have hdeg := pointPolynomial_degree a (show 0 < n by omega)
  have hp : pointPolynomial a n ≠ 0 := by intro h; rw [h,natDegree_zero] at hdeg; contradiction
  unfold point
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral q)]
  exact (natDegree_le_of_dvd (minpoly.dvd (base r) q hh) hp).trans hdeg.le

end
end Erdos364.CoverField
