import UpTensorFull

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
theorem gamma_all (i : P) (hM : IsUnit (M i)) (hS : ∀ σ a, 0 < S σ i a) :
    (∑ a, ∑ σ, gamma M S σ i a) = ∑ a, ∑ σ, Real.log (S σ i a) := by
  rw [sum_comm,sum_comm (f:=fun a σ => Real.log (S σ i a))]
  have hd : IsUnit (M i).det := hM.map Matrix.detMonoidHom
  have hu := unit_log _ hd
  conv_rhs => rw [← zero_add (∑ σ, ∑ a, Real.log (S σ i a)),← hu,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [gamma_full,squareRows,det_mul,det_diagonal,norm_mul,norm_prod]
  let f := σ.comp (algebraMap (𝓞 K) K)
  have he : ((overC (M i) σ).submatrix id (Equiv.refl _)).det = σ ((M i).det:K) :=
    (RingHom.map_det f (M i)).symm
  have hx : σ ((M i).det:K) ≠ 0 := (map_ne_zero σ).mpr
    (fun h => hd.ne_zero (RingOfIntegers.ext h))
  simp only [he,Equiv.refl_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hS σ _)]
  rw [Real.log_mul (norm_ne_zero_iff.mpr hx) (prod_pos (fun a _ => hS σ a)).ne',
      Real.log_prod (fun a _ => (hS σ a).ne')]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.gamma_all
