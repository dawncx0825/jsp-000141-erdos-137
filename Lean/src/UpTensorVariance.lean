import UpTensorGS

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

theorem variance (he : Monotone e.symm) (hM : ∀ i, IsUnit (M i))
    {k : ℕ} (hk : 0 < k) (y : Z → 𝓞 K) {G : ℝ} (hG : 1 ≤ G)
    (hy : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    (μ : (K →+* ℂ) → (∀ i, Fin (m i)) → ℂ)
    (ho : ∀ σ : K →+* ℂ, OrthogonalInputs (fun j x => σ (datum Φ j x) - μ σ j))
    (hm : ∀ (σ : K →+* ℂ) j, (𝔼 x, ‖σ (datum Φ j x) - μ σ j‖ ^ 2) ≤ size r S σ j ^ 2) :
    ∃ (ν : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
      (a : Fin n → Y → (K →+* ℂ) → ℂ), (∀ σ i x, 0 < ν σ i x) ∧
      (∀ σ i l, fronts M S σ i l = ∑ x : Reverse.Before (m i) l, Real.log (ν σ i x.val)) ∧
      PriorOnly (output M e Φ) a ∧ (∀ j (σ : K →+* ℂ), (𝔼 x : Y × Z,
        ‖adjusted k σ (output M e Φ j x.1 + k • y x.2) (a j x.1 σ)‖^2)
          ≤ Real.exp (chargeWidth k G (size r ν σ (e j))) ^ 2) := by
  choose U ν hl hu hp hd hv using local_gs M S hM hS
  let T := fun σ => lower e (U σ)
  refine ⟨ν,estimate (output M e Φ) (tensor M e) T μ,hp,hv,
    estimate_prior (output M e Φ) (tensor M e) T μ
      (fun σ => lower_tri e (U σ) he (hl σ)) (fun σ => lower_diag e (U σ) (hu σ)),?_⟩
  intro i σ
  have h := estimate_moment (output M e Φ) (tensor M e) T μ (datum Φ)
    (expansion M e Φ) i σ (ho σ) (size r S σ) (hm σ)
  have hh := h.trans_eq (tensor_sq M e r S σ i (U σ) (ν σ) (hd σ))
  have hpos : 0 < size r ν σ (e i) := mul_pos (hr σ) (prod_pos fun j _ => hp σ j _)
  refine adjusted_bound hk σ (output M e Φ i)
    (fun x => estimate (output M e Φ) (tensor M e) T μ i x σ) y
    (hh.trans (pow_le_pow_left₀ hpos.le (le_max_left _ (G*k)) 2)) ?_
    (chargeWidth_spec hk hG (size r ν σ (e i))).2.le
  exact fun z => (hy σ z).trans ((le_div_iff₀ (by positivity)).mpr (le_max_right ..))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.variance
