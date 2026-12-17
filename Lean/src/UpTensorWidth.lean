import UpTensorBounds
import ScalarFrameInvBound
import ScalarFrameDiagBound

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
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)

open Matrix Module Cold Reverse
variable (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)

def invCap (K : Type) [Field K] [NumberField K] (n : ℕ) (B : ℝ) :=
  (ceilingDet (Fin n) B)^(finrank ℚ K)

omit [Fintype P] [DecidableEq P] [Profiles] [IsGalois ℚ K] in
theorem length_lower (hM : ∀ i, IsUnit (M i))
    (hb : 1 ≤ B) (hu : ∀ i k (σ : K →ₐ[ℚ] ℂ) l, ‖σ (M i k l:K)‖ ≤ B)
    (hS : ∀ σ i a, 0 < S σ i a) (σ : K →+* ℂ) (i : P)
    {D : ℝ} (hD : 0 ≤ D) (hw : ∀ j, invCap K (m i) B * (m i * D) ≤ S σ i j)
    (a : Fin (m i)) : D ≤ lengthAt M S σ i a := by
  obtain ⟨U,ν,_,hd,hp,hs,hf⟩ := local_gs M S hM hS σ i
  rw [length_eq M S ν hp hf]
  let T := overC (M i) σ
  have ht : IsUnit T := (hM i).map ((σ.comp (algebraMap (𝓞 K) K)).mapMatrix)
  refine diagonal_bound T T⁻¹ U a (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht))
    (hd a) _ (hS σ i) (hp a) hD (hs a) ?_ (by simpa using Nat.zero_lt_of_lt a.isLt)
  intro j
  have hn : (M i).det ≠ 0 := ((hM i).map Matrix.detMonoidHom).ne_zero
  let v := RingHom.equivRatAlgHom K ℂ σ
  have hl : ‖T⁻¹ j a‖ ≤ invCap K (m i) B :=
    integral_inv (M i) hn hb (fun e k l => hu i k e l) v j a
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (hw j)

omit [DecidableEq P] [Profiles] [IsGalois ℚ K] in
theorem tensor_lower (hM : ∀ i, IsUnit (M i))
    (hb : 1 ≤ B) (hu : ∀ i k (σ : K →ₐ[ℚ] ℂ) l, ‖σ (M i k l:K)‖ ≤ B)
    (hS : ∀ σ i a, 0 < S σ i a) (r : (K →+* ℂ) → ℝ) (hr : ∀ σ, 0 < r σ)
    (D : P → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hw : ∀ σ i j, invCap K (m i) B * (m i * D i) ≤ S σ i j)
    {G : ℝ} {k : ℕ} (hw' : ∀ σ, G*k ≤ r σ * ∏ i, D i) (σ : K →+* ℂ) (j : Word m) :
    G*k ≤ size r (lengthAt M S) σ j :=
  (hw' σ).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => hD i) (fun i _ =>
      length_lower M S hM hb hu hS σ i (hD i) (hw σ i) (j i))) (hr σ).le)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tensor_lower
