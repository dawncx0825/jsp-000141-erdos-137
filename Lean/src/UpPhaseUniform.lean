import UpPhasePrice
namespace Erdos137.Relative.Hermite
open MvPolynomial
open scoped Classical
noncomputable section
variable {X α : Type} [TopologicalSpace X] {A : Type} [CommRing A] {z : X → α → ℂ}

theorem PolyLimit.uniform_price (a : X) (ha : z a = 0)
    (σ : A →+* ℂ) (hd : DenseRange σ)
    (r : α → ℝ) (hz : ∀ x i, ‖z x i‖ ≤ r i) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ f : X → ℂ, PolyLimit z f → f a = 0 → (∀ x, |(f x).re| ≤ B) →
      ∃ Q : MvPolynomial α A, Q.constantCoeff = 0 ∧
      ∀ x, ∀ δ : ℂ, ‖δ‖ ≤ η →
        ‖1 + (1-δ)*eval₂Hom σ (z x) Q‖ ≤ Real.exp ((f x).re + ε) := by
  let d := Real.exp (-B + ε/2)*(ε/2)
  have hd' : 0 < d := by unfold d; positivity
  let C := Real.exp (B + ε/2) + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨d/C,div_pos hd' hc,?_⟩
  intro f hf h0 hB
  obtain ⟨Q,η,hQ,hη,hq⟩ := hf.price a ha h0 σ hd r hz (half_pos he)
  refine ⟨Q,hQ,?_⟩
  intro x δ hδ
  let v := eval₂Hom σ (z x) Q
  let t := (f x).re + ε/2
  have hv : ‖1+v‖ ≤ Real.exp t := by
    simpa [v,t] using hq x 0 (by simpa using hη.le)
  have hu : ‖v‖ ≤ C := by
    have ht := norm_sub_le (1+v) 1
    rw [add_sub_cancel_left,norm_one] at ht
    exact ht.trans (add_le_add (hv.trans (Real.exp_le_exp.mpr
      (add_le_add (abs_le.mp (hB x)).2 le_rfl))) le_rfl)
  have hw : ‖δ*v‖ ≤ d := by
    rw [norm_mul]
    exact (mul_le_mul hδ hu (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hc.ne')
  have hl : d ≤ Real.exp t * (ε/2) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (add_le_add (abs_le.mp (hB x)).1 le_rfl)) (half_pos he).le
  change ‖1+(1-δ)*v‖ ≤ _
  rw [show 1+(1-δ)*v = 1+v-δ*v by ring,
      show (f x).re + ε = t + ε/2 by unfold t; ring, Real.exp_add]
  refine (norm_sub_le ..).trans ((add_le_add hv (hw.trans hl)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/2)) (Real.exp_pos t).le]

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.PolyLimit.uniform_price
