import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos364.CoverField
open Polynomial
noncomputable section

/-- The second factor eliminates the sign of the chosen square root of −1. -/
def equation (n : ℕ) : ℚ[X] :=
  (X^4-X^2+1)*(X^24+C (4*(n:ℚ)^2-2)*X^12+1)

abbrev FieldOf (n : ℕ) := (equation n).SplittingField

private theorem roots (n : ℕ) :
    ∃ ζ z : FieldOf n, ζ^4-ζ^2+1 = 0 ∧ z^24+(4*(n:FieldOf n)^2-2)*z^12+1 = 0 := by
  let K := FieldOf n
  let p : K[X] := X^4-X^2+1
  let q : K[X] := X^24+C (4*(n:K)^2-2)*X^12+1
  have hs : Splits (p*q) := by
    have h := Polynomial.SplittingField.splits (equation n)
    change Splits ((equation n).map (algebraMap ℚ K)) at h
    simpa [equation,p,q,C_eq_natCast] using h
  have hn : p*q ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    norm_num [p,q] at h0
  have hp : degree p ≠ 0 := by
    intro h
    have h4 := congrArg (fun f : K[X] => f.coeff 4) (eq_C_of_degree_eq_zero h)
    norm_num [p,coeff_X_pow,coeff_C,coeff_one] at h4
  have hq : degree q ≠ 0 := by
    intro h
    have h24 := congrArg (fun f : K[X] => f.coeff 24) (eq_C_of_degree_eq_zero h)
    simp only [q,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C,coeff_one] at h24
    norm_num at h24
  obtain ⟨ζ,hζ⟩ := (hs.of_dvd hn (dvd_mul_right p q)).exists_eval_eq_zero hp
  obtain ⟨z,hz⟩ := (hs.of_dvd hn (dvd_mul_left q p)).exists_eval_eq_zero hq
  exact ⟨ζ,z,by simpa [p] using hζ,by simpa [q] using hz⟩

theorem parameters (n : ℕ) :
    ∃ r ζ I z : FieldOf n, r^2 = 3 ∧ ζ^2-r*ζ+1 = 0 ∧ I^2 = -1 ∧
      z^12-1 = 2*I*n*z^6 ∧ I = 2*ζ-r := by
  obtain ⟨ζ,z,hζ,hz⟩ := roots n
  let r := 2*ζ-ζ^3
  let I := ζ^3
  have hr : r^2 = 3 := by unfold r; linear_combination (ζ^2-3)*hζ
  have hq : ζ^2-r*ζ+1 = 0 := by unfold r; linear_combination hζ
  have hi : I^2 = -1 := by unfold I; linear_combination (ζ^2+1)*hζ
  have hs : (z^12-1)^2 = (2*I*n*z^6)^2 := by
    linear_combination hz - 4*(n:FieldOf n)^2*z^12*hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · exact ⟨r,ζ,I,z,hr,hq,hi,he,by unfold I r; ring⟩
  · exact ⟨r,r-ζ,-I,z,hr,by linear_combination hq,by rw [neg_sq,hi],
      by linear_combination he,by unfold I r; ring⟩

/-- An ambient Galois number field for the split coordinates. No assertion
about the degree of the descended projective point is required here. -/
theorem exists_galois (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsGalois ℚ K ∧
      ∃ r ζ I z : K, r^2 = 3 ∧ ζ^2-r*ζ+1 = 0 ∧ I^2 = -1 ∧
        z^12-1 = 2*I*n*z^6 ∧ I = 2*ζ-r := by
  let : NumberField (FieldOf n) := NumberField.of_module_finite ℚ (FieldOf n)
  refine ⟨FieldOf n,inferInstance,inferInstance,?_,parameters n⟩
  exact { to_isSeparable := inferInstance, to_normal := inferInstance }

theorem exists_field (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      ∃ r ζ I z : K, r^2 = 3 ∧ ζ^2-r*ζ+1 = 0 ∧ I^2 = -1 ∧
        z^12-1 = 2*I*n*z^6 := by
  obtain ⟨K,f,nf,_,r,ζ,I,z,hr,hζ,hI,he,_⟩ := exists_galois n
  exact ⟨K,f,nf,r,ζ,I,z,hr,hζ,hI,he⟩

end
end Erdos364.CoverField
