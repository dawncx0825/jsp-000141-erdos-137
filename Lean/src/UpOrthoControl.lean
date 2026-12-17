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
  (R M : Matrix (Fin n) (Fin n) (𝓞 K)) (σ : K →+* ℂ) (S : Fin n → ℝ)
theorem dual_control :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : Matrix (Fin n) (Fin n) (𝓞 K)) (S : (K →+* ℂ) → Fin n → ℝ),
      IsUnit M → (∀ σ i, 0 < S σ i) → (∀ σ, S (star σ) = S σ) →
      ∀ (Q : Fin n → ℕ) (C δ : ℝ), (∀ i, 0 < Q i) → 0 ≤ C →
      (∀ σ i j, ‖stdFrame M σ (S σ) i j‖ ≤ C) →
      (∀ σ i, n * (n * (B*C)) + 1 ≤ δ * (Q i * lengthRow (stdFrame M σ (S σ)) i)) →
      ∃ R : Matrix (Fin n) (Fin n) (𝓞 K),
        R.IsLowerTriangular ∧ (∀ i, R i i = Q i) ∧ R.det ≠ 0 ∧ IsUnit (dual R M) ∧
        (∀ (σ : K →+* ℂ) i j, ‖σ ((R*M) i j:K)‖ * S σ j ≤ Real.exp δ * (Q i * (n*C))) ∧
        ∀ σ i, Real.log (lengthRow (stdFrame (dual R M) σ (doubled (S σ))) (dualOrder n (.inl i))) ≤
          Real.log (lengthRow (stdFrame M σ (S σ)) i) + Real.log (Q i) + δ := by
  obtain ⟨B,hB,h⟩ := round_bound (K:=K) (n:=n)
  refine ⟨B,hB,?_⟩
  intro M S hm hs hc Q C δ hq hC hu hw
  have hr (σ : K →+* ℂ) : stdFrame M (star σ) (S (star σ)) =
      (stdFrame M σ (S σ)).map (starRingEnd ℂ) := by
    rw [hc]
    ext i j
    simp only [stdFrame,squareRows,submatrix_apply,id_eq,mul_diagonal,overC,
      Matrix.map_apply,map_mul,Complex.conj_ofReal]
    rfl
  obtain ⟨R,hl,hd,hR⟩ := h _ (fun σ => std_ne M σ _ hm (hs σ)) hr Q C δ hC hu hw
  refine ⟨R,hl,hd,?_,dual_unit R M,
    fun σ i j => coeff_bound R M σ _ i j hm hC (hu σ) (hs σ) (hR σ i),
    fun σ i => dual_gamma R M σ _ i (Q i) (hq i) (hs σ) (hR σ i)⟩
  rw [Matrix.det_of_isLowerTriangular R hl]
  exact prod_ne_zero_iff.mpr fun i _ => by rw [hd]; exact_mod_cast (hq i).ne'

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.dual_control

