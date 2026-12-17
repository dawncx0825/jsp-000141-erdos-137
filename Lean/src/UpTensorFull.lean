import UpTensorUnit
import UpTensorLengths

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
open Matrix Cold Erdos137.Price
variable {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

variable (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)

omit [Fintype P] [DecidableEq P] in
theorem gamma_full (σ : K →+* ℂ) (i : P) :
    (∑ a, gamma M S σ i a) =
      Real.log ‖(squareRows (M i) (Equiv.refl _) σ (S σ i)).det‖ := by
  let f := fronts M S σ i
  unfold gamma
  rw [Fin.sum_univ_eq_sum_range (fun a => f (a+1)-f a),sum_range_sub]
  let U := squareRows (M i) (Equiv.refl _) σ (S σ i)
  let e : Reverse.Before (m i) (m i) ≃ Fin (m i) :=
    ⟨Subtype.val,fun a => ⟨a,a.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  have he : Reverse.front U (m i) * (Reverse.front U (m i))ᴴ =
      (U*Uᴴ).submatrix e e := by
    ext a b : 1
    rfl
  have hz : f 0 = 0 := by
    letI : IsEmpty (Reverse.Before (m i) 0) := ⟨fun a => (Nat.not_lt_zero _ a.property).elim⟩
    simp [f,fronts,logNorm,Matrix.det_isEmpty]
  rw [hz,sub_zero]
  change logNorm (Reverse.front U (m i)) = Real.log ‖U.det‖
  rw [logNorm,he,det_submatrix_equiv_self,det_mul,det_conjTranspose,norm_mul,norm_star]
  by_cases hn : ‖U.det‖ = 0
  · simp [hn]
  rw [Real.log_mul hn hn]
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.gamma_full
