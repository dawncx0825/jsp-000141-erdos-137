import UpOrthoSym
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
  (M : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ)

def triangularRows (R : Matrix (Fin n) (Fin n) (𝓞 K)) (σ : K →+* ℂ) :=
  R.map (σ.comp (algebraMap (𝓞 K) K)) * M σ

theorem round_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ M : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ,
      (∀ σ, (M σ).det ≠ 0) → (∀ σ, M (star σ) = (M σ).map (starRingEnd ℂ)) →
      ∀ (Q : Fin n → ℕ) (C δ : ℝ), 0 ≤ C → (∀ σ i j, ‖M σ i j‖ ≤ C) →
      (∀ σ i, n * (n * (B*C)) + 1 ≤ δ * (Q i * lengthRow (M σ) i)) →
      ∃ R : Matrix (Fin n) (Fin n) (𝓞 K),
        R.IsLowerTriangular ∧ (∀ i, R i i = Q i) ∧
        ∀ σ i, (∑ j, ‖triangularRows M R σ i j‖^2) + 1 ≤
          (Real.exp δ * (Q i * lengthRow (M σ) i))^2 := by
  obtain ⟨B,hB,h⟩ := triangular_round (E:=K) (n:=n)
  refine ⟨B,hB,?_⟩
  intro M hn hs Q C δ hc hm he
  obtain ⟨A,hl,hd,hc',hu⟩ := symmetric_factor M hn hs
  obtain ⟨R,hr,hq,hR⟩ := h Q A hl hd hc'
  refine ⟨R,hr,hq,fun σ i => ?_⟩
  have hb : 0 ≤ B := zero_le_one.trans hB
  have h₁ : 0 ≤ lengthRow (M σ) i := (Real.exp_pos _).le
  refine row_padding (x:=fun j => Q i * (A σ * M σ) i j) (by positivity) (by positivity)
    ?_ (row_error R σ Q (A σ) (M σ) (hR σ) hb (hm σ) i) (he σ i)
  simp only [norm_mul,Complex.norm_natCast,mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hu σ i) (sq_nonneg _)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.round_bound
