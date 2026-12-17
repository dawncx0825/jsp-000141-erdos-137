import UpOrthoDual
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
  (R M : Matrix (Fin n) (Fin n) (𝓞 K)) (σ : K →+* ℂ) (S : Fin n → ℝ)

theorem row_small {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i j, ‖stdFrame M σ S i j‖ ≤ C) (hm : IsUnit M)
    (hs : ∀ i, 0 < S i) (i : Fin n) :
    lengthRow (stdFrame M σ S) i ≤ n*C := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (row_min _ (std_ne M σ S hm hs) i).trans ?_
  refine (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n))
    (sq_nonneg _)

theorem row_large {C L : ℝ} (hm : IsUnit M) (hc : 1 ≤ C)
    (h : ∀ i (v : K →ₐ[ℚ] ℂ) j, ‖v (M i j:K)‖ ≤ C)
    (hs : ∀ i, 0 < S i) (hL : 0 ≤ L)
    (hw : ∀ j, invCap K n C * (n * L) ≤ S j) (i : Fin n) :
    L ≤ lengthRow (stdFrame M σ S) i :=
  length_lower (K:=K) (m:=fun _ : Unit => n) (fun _ => M) (fun _ _ => S)
    (fun _ => hm) hc (fun _ => h) (fun _ _ => hs) σ () hL hw i

theorem coeff_bound (i j : Fin n) {C δ : ℝ} {Q : ℕ}
    (hm : IsUnit M) (hc : 0 ≤ C) (h : ∀ i j, ‖stdFrame M σ S i j‖ ≤ C)
    (hs : ∀ i, 0 < S i)
    (hb : (∑ j, ‖(overC R σ * stdFrame M σ S) i j‖^2) + 1 ≤
          (Real.exp δ * (Q * lengthRow (stdFrame M σ S) i))^2) :
    ‖σ ((R*M) i j:K)‖ * S j ≤ Real.exp δ * (Q * (n*C)) := by
  have ht : overC (R*M) σ = overC R σ * overC M σ :=
    (σ.comp (algebraMap (𝓞 K) K)).mapMatrix.map_mul _ _
  have he : ‖(overC R σ * stdFrame M σ S) i j‖ = ‖σ ((R*M) i j:K)‖ * S j := by
    have hf : stdFrame M σ S = overC M σ * diagonal (fun j => (S j:ℂ)) := rfl
    rw [hf,← Matrix.mul_assoc,← ht,mul_diagonal,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (hs j)]
    rfl
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (row_small M σ S hc h hm hs i) (by positivity)) (Real.exp_pos _).le)
  have hp : 0 < lengthRow (stdFrame M σ S) i := Real.exp_pos _
  apply le_of_sq_le_sq _ (by positivity)
  exact (single_le_sum (f:=fun j => ‖(overC R σ * stdFrame M σ S) i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans ((le_add_of_nonneg_right zero_le_one).trans hb)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.row_large
#print axioms Erdos137.Calibration.coeff_bound
