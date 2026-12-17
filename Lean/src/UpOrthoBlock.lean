import UpOrthoRound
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

def dualOrder (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

def dual (R M : Matrix (Fin n) (Fin n) (𝓞 K)) :=
  (Reverse.complete (R*M)).submatrix (dualOrder n).symm finSumFinEquiv.symm

def doubled (S : Fin n → ℝ) : Fin (n+n) → ℝ :=
  Sum.elim S (fun _ => 1) ∘ finSumFinEquiv.symm

theorem dual_unit : IsUnit (dual R M) :=
  (Matrix.isUnit_submatrix_equiv _ _).mpr (Reverse.reverse_unit (R*M))

def stdFrame := squareRows M (Equiv.refl _) σ S

theorem dual_norm (i : Fin n) :
    (∑ j, ‖stdFrame (dual R M) σ (doubled S) (dualOrder n (.inl i)) j‖^2) =
      (∑ j, ‖(overC R σ * stdFrame M σ S) i j‖^2) + 1 := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have ht : overC (R*M) σ = overC R σ * overC M σ :=
      (σ.comp (algebraMap (𝓞 K) K)).mapMatrix.map_mul _ _
    have hf : stdFrame M σ S = overC M σ * diagonal (fun j => (S j:ℂ)) := rfl
    rw [hf,← Matrix.mul_assoc,← ht]
    simp only [stdFrame,squareRows,mul_diagonal,submatrix_apply,Equiv.refl_apply,id_eq,
      overC,Matrix.map_apply,dual,doubled,Function.comp_apply,Equiv.symm_apply_apply,
      Reverse.complete,fromBlocks_apply₁₁,Sum.elim_inl]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [stdFrame,squareRows,mul_diagonal,submatrix_apply,Equiv.refl_apply,id_eq,
      overC,Matrix.map_apply,dual,doubled,Function.comp_apply,Equiv.symm_apply_apply,
      Reverse.complete,fromBlocks_apply₁₂,Sum.elim_inr]
    simp
  intro j _ hj
  simp only [stdFrame,squareRows,mul_diagonal,submatrix_apply,Equiv.refl_apply,id_eq,
      overC,Matrix.map_apply,dual,doubled,Function.comp_apply,Equiv.symm_apply_apply,
      Reverse.complete,fromBlocks_apply₁₂,Sum.elim_inr]
  simp [hj.symm]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.dual_norm
#print axioms Erdos137.Calibration.dual_unit
