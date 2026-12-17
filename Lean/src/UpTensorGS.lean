import UpTensorMatrix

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

def size (σ : K →+* ℂ) (a : ∀ i, Fin (m i)) := r σ * ∏ i, S σ i (a i)

def fronts (σ : K →+* ℂ) (i : P) (l : ℕ) :=
  logNorm (Reverse.front (squareRows (M i) (Equiv.refl _) σ (S σ i)) l)

theorem tensor_sq (σ : K →+* ℂ) (j : Fin n)
    (U : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (ν : ∀ i, Fin (m i) → ℝ)
    (hu : ∀ i a, (∑ l, ‖(U i * overC (M i) σ) a l‖ ^ 2 * S σ i l ^ 2) = ν i a ^ 2) :
    (∑ a, ‖(lower e U * overC (tensor M e) σ) j a‖ ^ 2 * size r S σ a ^ 2) =
      (r σ * ∏ i, ν i (e j i)) ^ 2 := by
  rw [mul_pow,← prod_pow]
  simp_rw [← hu]
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [product_mul,size,norm_prod,mul_pow,← prod_pow,← prod_pow,prod_mul_distrib]
  ring

omit [Fintype P] [DecidableEq P] in
theorem local_gs (hM : ∀ i, IsUnit (M i))
    (hS : ∀ σ i a, 0 < S σ i a) (σ : K →+* ℂ) (i : P) :
    ∃ (U : Matrix (Fin (m i)) (Fin (m i)) ℂ) (ν : Fin (m i) → ℝ), U.IsLowerTriangular ∧
      (∀ a, U a a = 1) ∧ (∀ a, 0 < ν a) ∧
      (∀ a, (∑ l, ‖(U * overC (M i) σ) a l‖ ^ 2 * S σ i l ^ 2) = ν a ^ 2) ∧
      (∀ l, fronts M S σ i l = ∑ a : Reverse.Before (m i) l, Real.log (ν a.val)) :=
  scaled_gs (M i) (Equiv.refl _) σ (S σ i) (hS σ i) ((hM i).map Matrix.detMonoidHom).ne_zero

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tensor_sq
#print axioms Erdos137.Calibration.local_gs
