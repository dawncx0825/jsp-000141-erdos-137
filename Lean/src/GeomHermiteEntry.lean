import GeomHermiteExp
import Mathlib.Algebra.MvPolynomial.Coeff

/- Algebraic entries of the coupled array. The quadratic coefficient
   is an explicit scalar, equal to 1/(2b) at the analytic place. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.Gauss Finset MvPolynomial
variable {ν A B : Type} [Fintype ν] [CommRing A] [CommRing B]

def quad (a : A) (y : ν → A) (Z : ν → ν → A) : MvPolynomial ν A :=
  ∑ i, C (y i) * X i - C a * ∑ i, X i * (∑ j, C (Z i j) * X j)

theorem quad_const (a : A) (y : ν → A) (Z : ν → ν → A) :
    (quad a y Z).coeff 0 = 0 := by
  change constantCoeff (quad a y Z) = 0
  simp [quad]

theorem map_quad (σ : A →+* B) (a : A) (y : ν → A) (Z : ν → ν → A) :
    MvPolynomial.map σ (quad a y Z) =
      quad (σ a) (fun i => σ (y i)) (fun i j => σ (Z i j)) := by
  simp [quad]

variable [Algebra ℚ A] [Algebra ℚ B]

def entry (a : A) (y : ν → A) (Z : ν → ν → A) (d : ν →₀ ℕ) : A :=
  (∏ i, (d i).factorial : ℕ) * expCoeff (quad a y Z) d

omit [Fintype ν] in
theorem map_expCoeff (σ : A →+* B) (P : MvPolynomial ν A) (d : ν →₀ ℕ) :
    σ (expCoeff P d) = expCoeff (MvPolynomial.map σ P) d := by
  unfold expCoeff
  simp only [← coeff_map, expTrunc, map_sum, map_mul, RingHom.map_rat_algebraMap, map_pow]

theorem map_entry (σ : A →+* B) (a : A) (y : ν → A) (Z : ν → ν → A) (d : ν →₀ ℕ) :
    σ (entry a y Z d) = entry (σ a) (fun i => σ (y i)) (fun i j => σ (Z i j)) d := by
  rw [entry, map_mul, map_natCast, map_expCoeff, map_quad, entry]

private theorem multi_fact (d : ν →₀ ℕ) :
    (∏ i, (d i).factorial) * d.multinomial = d.degree.factorial := by
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _), Nat.multinomial_spec]
  congr 1
  exact (d.sum_fintype (fun _ j => j) (fun _ => rfl)).symm

theorem entry_zero (a : A) (y : ν → A) (d : ν →₀ ℕ) :
    entry a y 0 d = mon d y := by
  have hq : quad a y 0 = ∑ i, y i • (X i : MvPolynomial ν A) := by
    simp [quad, smul_eq_C_mul]
  have he : (∏ i, (d i).factorial : ℕ) * (algebraMap ℚ A (d.degree.factorial : ℚ)⁻¹ *
      (d.multinomial : A)) = 1 := by
    rw [mul_left_comm, ← Nat.cast_mul, multi_fact,
      ← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀, map_one]
    exact_mod_cast (Nat.factorial_pos _).ne'
  unfold entry expCoeff expTrunc
  rw [hq]
  simp only [coeff_sum, coeff_C_mul, coeff_linearCombination_X_pow_of_fintype,
    show (d.sum fun _ m => m) = d.degree from rfl, mul_ite, mul_zero, sum_ite_eq, mem_range,
    Nat.lt_succ_self, ite_true]
  rw [← mul_assoc (algebraMap ℚ A _), ← mul_assoc, he, one_mul]
  rfl

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.entry_zero
#print axioms Erdos137.Relative.Hermite.map_entry
