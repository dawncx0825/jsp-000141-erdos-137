import UpTensorCombined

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
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

open Matrix

def whole : Matrix (Word m) (Word m) (𝓞 K) := Matrix.of fun i j => ∏ u, M u (i u) (j u)

omit [NumberField K] [Profiles] in
theorem whole_mul (T : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K)) :
    whole M * whole T = whole (fun i => M i * T i) := by
  ext i j : 1
  simp only [whole,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,prod_mul_distrib]

omit [NumberField K] [Profiles] in
theorem whole_id : whole (K:=K) (m:=m) (fun _ => 1) = 1 := by
  ext i j : 1
  by_cases h : i = j
  · subst i; simp [whole,Matrix.one_apply]
  obtain ⟨u,hu⟩ : ∃ u, i u ≠ j u := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact prod_eq_zero (mem_univ u) (Matrix.one_apply_ne hu)

omit [NumberField K] [Profiles] in
theorem whole_inverse (h : ∀ i, IsUnit (M i)) :
    ∃ W : Matrix (Word m) (Word m) (𝓞 K), W * whole M = 1 := by
  choose T hT using fun i => (h i).exists_left_inv
  refine ⟨whole T,?_⟩
  rw [whole_mul,show (fun i => T i * M i) = fun _ => 1 from funext hT,whole_id]

omit [IsGalois ℚ K] [Profiles] [NumberField K] [Fintype Y] [Nonempty Y] in
theorem restore (h : ∀ i, IsUnit (M i)) :
    ∃ W : Matrix (Word m) (Word m) (𝓞 K), ∀ j x,
      datum Φ j x = ∑ a, W j a * wordForm M Φ a x := by
  obtain ⟨W,hw⟩ := whole_inverse M h
  refine ⟨W,fun j x => ?_⟩
  have hz : (fun a => wordForm M Φ a x) = whole M *ᵥ fun b => datum Φ b x :=
    funext fun a => datum_expand Φ _ x
  change _ = (W *ᵥ fun a => wordForm M Φ a x) j
  rw [hz,Matrix.mulVec_mulVec,hw,Matrix.one_mulVec]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.restore
