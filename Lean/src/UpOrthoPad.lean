import UpOrthoBound
import ScalarFramePlaces
import ScalarFrameRound
namespace Erdos137.Calibration
open Finset NumberField Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Reverse Erdos137.Price
open scoped Classical ComplexConjugate
noncomputable section
variable {n : ℕ}

theorem row_padding {x y : Fin n → ℂ} {L b δ : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hx : (∑ i, ‖x i‖^2) ≤ L^2) (he : ∀ i, ‖y i-x i‖ ≤ b)
    (hδ : (n:ℝ)*b + 1 ≤ δ*L) :
    (∑ i, ‖y i‖^2) + 1 ≤ (Real.exp δ * L)^2 := by
  have h (i : Fin n) : ‖y i‖^2 ≤ ‖x i‖^2 + (2*b*L + b^2) := by
    have ht := (norm_le_norm_sub_add (y i) (x i)).trans (add_le_add (he i) le_rfl)
    have hu : ‖x i‖ ≤ L := le_of_sq_le_sq
      ((single_le_sum (f:=fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hx) hL
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,mul_le_mul_of_nonneg_left hu hb]
  have ht := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hn : (n:ℝ)*b^2 ≤ ((n:ℝ)*b)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)) (sq_nonneg _)
  have hl : L + ((n:ℝ)*b + 1) ≤ Real.exp δ * L := by
    linarith only [hδ,mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) hL]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
  nlinarith only [ht,hx,hn,hL,mul_nonneg (Nat.cast_nonneg n) hb]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.row_padding
