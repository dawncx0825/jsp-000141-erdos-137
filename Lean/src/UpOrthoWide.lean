import UpOrthoControl
import UpOrthoScale
import Mathlib.Data.Fin.Rev
import UpOrthoPad
import ScalarFramePlaces
import ScalarFrameRound
namespace Erdos137.Calibration
open Finset NumberField Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Reverse Erdos137.Price
open scoped Classical ComplexConjugate
noncomputable section
variable {n : ℕ}
  {K : Type} [Field K] [NumberField K]

open Filter Real Module

theorem wide_entry_scale (n : ℕ) (δ : ℝ) :
    ∀ᶠ x : ℝ in atTop, exp δ * (exp (2*x^3) * (n * (exp (x^2)*exp (x^2)))) ≤
      exp (3*x^3) * exp (-(x^2)) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).eventually
      (eventually_ge_atTop (δ+n))] with x hx hx'
  have h : (n:ℝ) ≤ exp n := by linarith [add_one_le_exp n]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (mul_nonneg (exp_pos _).le (exp_pos _).le)) (exp_pos _).le) (exp_pos _).le).trans ?_
  simp only [← Real.exp_add,Real.exp_le_exp]
  change δ+n ≤ x^2 at hx'
  linarith only [hx',mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem rounding_scale_pair (K : Type) [Field K] [NumberField K] (n : ℕ) {B δ : ℝ}
    (hb : 1 ≤ B) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, n * (n * (B*(exp (x^2)*exp (x^2)))) + 1 ≤
      δ * (exp (x^3) * inverseWidth K n x) := by
  let c := (n:ℝ)*finrank ℚ K+2
  filter_upwards [eventually_ge_atTop (c+3),
    (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).eventually
      (eventually_ge_atTop (((n:ℝ)*n*B+1)/δ))] with x hx hx'
  have h₀ := (div_le_iff₀ hd).mp (show ((n:ℝ)*n*B+1)/δ ≤ x^2 from hx')
  have h₁ : (n:ℝ)*n*B+1 ≤ δ * Real.exp (x^2) := by
    linarith only [h₀,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x^2)) hd.le,hd]
  have h₂ : 1 ≤ exp (x^2) := one_le_exp (sq_nonneg _)
  refine le_trans (b:=δ * exp (x^2) * (exp (x^2)*exp (x^2))) ?_ ?_
  · have hh := one_le_mul_of_one_le_of_one_le h₂ h₂
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ exp (x^2)*exp (x^2) by positivity)]
  change _ ≤ δ * (exp (x^3)*exp (-c*x^2))
  rw [mul_assoc,← exp_add,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem wide_dual (K : Type) [Field K] [NumberField K] (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (M : Matrix (Fin n) (Fin n) (𝓞 K)) (S : (K →+* ℂ) → Fin n → ℝ),
      IsUnit M → (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (M i j:K)‖ ≤ exp (x^2)) →
      (∀ σ i, S σ i ∈ Set.Icc (exp (-(x^2))) (exp (x^2))) → (∀ σ, S (star σ) = S σ) →
      ∀ Q : Fin n → ℕ, (∀ i, (Q i:ℝ) ∈ Set.Icc (exp (x^3)) (exp (2*x^3))) →
      ∃ R : Matrix (Fin n) (Fin n) (𝓞 K),
        R.IsLowerTriangular ∧ (∀ i, R i i = Q i) ∧ R.det ≠ 0 ∧ IsUnit (dual R M) ∧
        (∀ (σ : K →+* ℂ) i j, ‖σ ((R*M) i j:K)‖ ≤ exp (3*x^3)) ∧
        ∀ σ i, Real.log (lengthRow (stdFrame (dual R M) σ (doubled (S σ))) (dualOrder n (.inl i))) ≤
          Real.log (lengthRow (stdFrame M σ (S σ)) i) + Real.log (Q i) + δ := by
  obtain ⟨B,hB,h⟩ := dual_control (K:=K) (n:=n)
  filter_upwards [inverse_small K n,rounding_scale_pair K n hB hd,wide_entry_scale n δ] with x hi hr he
  intro M S hm hM hS hstar Q hQ
  have hs (σ i) := (exp_pos _).trans_le (hS σ i).1
  have hC := Real.one_le_exp (sq_nonneg x)
  have hq (i) : 0 < Q i := by exact_mod_cast (exp_pos _).trans_le (hQ i).1
  have hw (σ i j) : ‖stdFrame M σ (S σ) i j‖ ≤ exp (x^2)*exp (x^2) := by
    rw [stdFrame,squareRows,mul_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs _ _)]
    exact mul_le_mul (hM (RingHom.equivRatAlgHom K ℂ σ) i j)
      (hS σ j).2 (hs σ j).le (exp_pos _).le
  obtain ⟨R,hl,hdiag,hdet,hu,hb,hg⟩ := h M S hm hs hstar Q (exp (x^2)*exp (x^2)) δ hq (by positivity) hw
    (fun σ i => hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hQ i).1
      (row_large M σ (S σ) hm hC (fun i v j => hM v i j) (hs σ) (exp_pos _).le
        (fun j => hi.trans (hS σ j).1) i) (exp_pos _).le (by positivity)) hd.le))
  refine ⟨R,hl,hdiag,hdet,hu,fun σ i j => ?_,hg⟩
  apply le_of_mul_le_mul_right _ (hs σ j)
  exact (hb σ i j).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hQ i).2 (by positivity)) (exp_pos _).le).trans (he.trans
      (mul_le_mul_of_nonneg_left (hS σ j).1 (exp_pos _).le)))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.wide_dual

#print axioms Erdos137.Calibration.rounding_scale_pair
