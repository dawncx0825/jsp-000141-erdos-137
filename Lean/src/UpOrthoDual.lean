import UpOrthoBlock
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

theorem std_ne (hu : IsUnit M) (hs : ∀ j, 0 < S j) :
    (stdFrame M σ S).det ≠ 0 :=
  square_ne M (Equiv.refl _) σ S hs (hu.map Matrix.detMonoidHom).ne_zero

theorem doubled_pos (hs : ∀ j, 0 < S j) : ∀ i, 0 < doubled S i := by
  intro i
  unfold doubled
  rw [Function.comp_apply]
  cases finSumFinEquiv.symm i
  · exact hs _
  exact zero_lt_one

theorem dual_gamma (i : Fin n) (Q : ℕ) (hq : 0 < Q) {δ : ℝ} (hs : ∀ j, 0 < S j)
    (hb : (∑ j, ‖(overC R σ * stdFrame M σ S) i j‖^2) + 1 ≤
          (Real.exp δ * (Q * lengthRow (stdFrame M σ S) i))^2) :
    Real.log (lengthRow (stdFrame (dual R M) σ (doubled S)) (dualOrder n (.inl i))) ≤
      Real.log (lengthRow (stdFrame M σ S) i) + Real.log Q + δ := by
  have h := row_min _ (std_ne _ σ _ (dual_unit R M) (doubled_pos S hs)) (dualOrder n (.inl i))
  rw [dual_norm] at h
  have hp : 0 < lengthRow (stdFrame M σ S) i := Real.exp_pos _
  have hu := le_of_sq_le_sq (h.trans hb) (by positivity)
  refine (Real.log_le_log (Real.exp_pos _) hu).trans_eq ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by positivity) hp.ne']
  ring

theorem dual_exists :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : Matrix (Fin n) (Fin n) (𝓞 K)) (S : (K →+* ℂ) → Fin n → ℝ),
      IsUnit M → (∀ σ i, 0 < S σ i) → (∀ σ, S (star σ) = S σ) →
      ∀ (Q : Fin n → ℕ) (C δ : ℝ), (∀ i, 0 < Q i) → 0 ≤ C →
      (∀ σ i j, ‖stdFrame M σ (S σ) i j‖ ≤ C) →
      (∀ σ i, n * (n * (B*C)) + 1 ≤ δ * (Q i * lengthRow (stdFrame M σ (S σ)) i)) →
      ∃ R : Matrix (Fin n) (Fin n) (𝓞 K),
        R.IsLowerTriangular ∧ (∀ i, R i i = Q i) ∧ R.det ≠ 0 ∧ IsUnit (dual R M) ∧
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
  refine ⟨R,hl,hd,?_,dual_unit R M,fun σ i => dual_gamma R M σ _ i (Q i) (hq i) (hs σ) (hR σ i)⟩
  rw [Matrix.det_of_isLowerTriangular R hl]
  exact prod_ne_zero_iff.mpr fun i _ => by rw [hd]; exact_mod_cast (hq i).ne'

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.dual_exists

