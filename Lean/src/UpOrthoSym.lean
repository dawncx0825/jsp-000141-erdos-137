import UpOrthoLength
import ScalarFramePlaces
import ScalarFrameRound
namespace Erdos137.Calibration
open Finset NumberField Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Reverse Erdos137.Price
open scoped Classical ComplexConjugate
noncomputable section
variable {n : ℕ}
  {K : Type} [Field K] [NumberField K]
  (M : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ)

theorem conj_mean (a b : ℂ) : ‖(a+conj b)/2‖^2 ≤ (‖a‖^2 + ‖b‖^2)/2 := by
  have ht := norm_add_le a (conj b)
  rw [Complex.norm_conj] at ht
  rw [norm_div,Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖a‖-‖b‖),pow_le_pow_left₀ (norm_nonneg _) ht 2]

theorem symmetric_factor (hn : ∀ σ, (M σ).det ≠ 0)
    (hs : ∀ σ, M (star σ) = (M σ).map (starRingEnd ℂ)) :
    ∃ A : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ, (∀ σ, (A σ).IsLowerTriangular) ∧
      (∀ σ i, A σ i i = 1) ∧ (∀ σ i j, A (star σ) i j = conj (A σ i j)) ∧
      ∀ σ i, (∑ j, ‖(A σ * M σ) i j‖^2) ≤ lengthRow (M σ) i ^ 2 := by
  choose U hl hd hu _ using fun σ => orthogonal_factor _ (hn σ)
  let A := fun σ => Matrix.of fun i j => (U σ i j + conj (U (star σ) i j))/2
  refine ⟨A,fun σ i j hij => ?_, fun σ i => ?_,fun σ i j => ?_,?_⟩
  · simp [A,hl σ hij,hl (star σ) hij]
  · simp [A,hd]
  · simp [A,add_comm,map_ofNat]
  intro σ i
  have he (j) : (A σ * M σ) i j =
      ((U σ * M σ) i j + conj ((U (star σ) * M (star σ)) i j))/2 := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum,← sum_add_distrib,
      Finset.sum_div,hs]
    refine sum_congr rfl fun k _ => ?_
    simp [A]; ring
  simp_rw [he]
  refine (sum_le_sum fun j _ => conj_mean _ _).trans_eq ?_
  rw [← Finset.sum_div,sum_add_distrib,hu,hu,hs,star_length]
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.symmetric_factor


