import UpOrthoSize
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

def inverseWidth (K : Type) [Field K] [NumberField K] (n : ℕ) (x : ℝ) :=
  exp (-((n:ℝ)*finrank ℚ K+2)*x^2)

theorem inverse_small (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      invCap K n (exp (x^2)) * (n * inverseWidth K n x) ≤ exp (-(x^2)) := by
  let e := finrank ℚ K
  let a := (Fintype.card (Equiv.Perm (Fin n)):ℝ)
  filter_upwards [(tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).eventually
    (eventually_ge_atTop (a^e*n))] with x hx
  simp only [invCap,ceilingDet,inverseWidth,Fintype.card_fin,mul_pow,← Real.exp_nat_mul]
  have h : a^e * n ≤ exp (x^2) := (show a^e*n ≤ x^2 from hx).trans
    (by linarith [Real.add_one_le_exp (x^2)])
  change (a^e * exp (e*(n*x^2))) * (n*exp (-((n:ℝ)*e+2)*x^2)) ≤ _
  rw [show (a^e * exp (e*(n*x^2))) * (n*exp (-((n:ℝ)*e+2)*x^2)) =
    (a^e*n)*(exp (e*(n*x^2))*exp (-((n:ℝ)*e+2)*x^2)) by ring]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem rounding_scale (K : Type) [Field K] [NumberField K] (n : ℕ) {B δ : ℝ}
    (hb : 1 ≤ B) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, n * (n * (B*exp (x^2))) + 1 ≤
      δ * (exp (x^3) * inverseWidth K n x) := by
  let c := (n:ℝ)*finrank ℚ K+2
  filter_upwards [eventually_ge_atTop (c+2),
    (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).eventually
      (eventually_ge_atTop (((n:ℝ)*n*B+1)/δ))] with x hx hx'
  have h₀ := (div_le_iff₀ hd).mp (show ((n:ℝ)*n*B+1)/δ ≤ x^2 from hx')
  have h₁ : (n:ℝ)*n*B+1 ≤ δ * Real.exp (x^2) := by
    linarith only [h₀,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x^2)) hd.le,hd]
  have h₂ : 1 ≤ exp (x^2) := one_le_exp (sq_nonneg _)
  refine le_trans (b:=δ * exp (x^2) * exp (x^2)) ?_ ?_
  · linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (x^2)).le]
  change _ ≤ δ * (exp (x^3)*exp (-c*x^2))
  rw [mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.inverse_small
#print axioms Erdos137.Calibration.rounding_scale

