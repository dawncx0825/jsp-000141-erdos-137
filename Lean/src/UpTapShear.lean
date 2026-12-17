import UpTapClear
import UpPowerEstimate
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar Erdos137.Up Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F E] [Algebra K E]
  {I : Type} [Fintype I] [DecidableEq I] (σ : Gal(E/ℚ)) (v : FinPlace E)

open Erdos137.PrimeSplit
theorem shift_bound (n : ℕ) (z : E) (hz : v.abv z ≤ 1) (i k : Fin (n+1)) :
    v.abv (rho n !![1,-z;0,1] i k) ≤ 1 := by
  have hh := rho_limits v.abv 0 0 0 (sumCost_fin v) n !![1,-z;0,1]
    (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp [map_neg_eq_map,hz]) i k
  simpa using hh

theorem mul_bound (U V : Matrix I I E) (r : ℝ) (hr : 0 ≤ r)
    (hU : ∀ i k, v.abv (U i k) ≤ r) (hV : ∀ i k, v.abv (V i k) ≤ 1) (i k : I) :
    v.abv ((U*V) i k) ≤ r := by
  rw [Matrix.mul_apply]
  refine sum_induction _ _ (fun x y hx hy => (v.isNonarchimedean x y).trans (max_le hx hy))
    (by simpa using hr) ?_
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.abv.nonneg _) (hV j k)).trans (hU i j)

theorem shear (n : ℕ) (z : E) (hz : v.abv z ≤ 1) (U : Matrix (Fin (n+1)) (Fin (n+1)) E)
    (r : ℝ) (hr : 0 ≤ r) (hU : ∀ i k, v.abv (U i k) ≤ r) :
    ∃ Q, U = Q * rho n !![1,z;0,1] ∧ ∀ i k, v.abv (Q i k) ≤ r := by
  refine ⟨U * rho n !![1,-z;0,1],?_,mul_bound v _ _ _ hr hU (shift_bound v n z hz)⟩
  have he : !![(1:E),-z;0,1] * !![1,z;0,1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [Matrix.mul_assoc,← rho_mul,he,rho_one,Matrix.mul_one]

end
end Erdos137.Taps
#print axioms Erdos137.Taps.shear
