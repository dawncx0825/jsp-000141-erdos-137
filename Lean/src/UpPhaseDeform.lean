import UpPhaseApprox
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.Gauss MvPolynomial Finset Erdos137.Phase
open scoped Classical
noncomputable section
variable {α A : Type} [CommRing A] (σ : A →+* ℂ) (hd : DenseRange σ)
  (r : α → ℝ) (hr : ∀ i, 0 ≤ r i) (P : MvPolynomial α ℂ)
  (h0 : MvPolynomial.eval (fun _ => 0) P = 0)
  {ε : ℝ} (he : 0 < ε)

include hd hr h0 he in
theorem deformed_exp :
    ∃ (Q : MvPolynomial α A) (η : ℝ), Q.constantCoeff = 0 ∧ 0 < η ∧
      ∀ z : α → ℂ, (∀ i, ‖z i‖ ≤ r i) → ∀ δ : ℂ, ‖δ‖ ≤ η →
        ‖1 + (1-δ)*eval₂Hom σ z Q‖ ≤ Real.exp ((eval z P).re + ε) := by
  obtain ⟨B,hB⟩ := exp_box r P
  let d := Real.exp (-B)*ε/2
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨Q,hQ,h⟩ := approximate_exp σ hd r hr P h0 hd'
  let C := Real.exp B + d + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨Q,d/C,hQ,div_pos hd' hc,?_⟩
  intro z hz δ hδ
  let a := eval₂Hom σ z Q
  let t := eval z P
  have ha : ‖1+a‖ ≤ Real.exp t.re + d := by
    have hv := norm_le_norm_sub_add (1+a) (Complex.exp t)
    rw [Complex.norm_exp] at hv
    exact hv.trans (by rw [add_comm]; exact add_le_add le_rfl (h z hz).le)
  have hab : |t.re| ≤ B := (Complex.abs_re_le_norm t).trans (hB z hz)
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp hab).2
  have h₂ := Real.exp_le_exp.mpr (abs_le.mp hab).1
  have h₃ : ‖a‖ ≤ C := by
    have ht := norm_sub_le (1+a) 1
    rw [add_sub_cancel_left,norm_one] at ht
    exact ht.trans (add_le_add (ha.trans (add_le_add h₁ le_rfl)) le_rfl)
  have h₄ : ‖δ*a‖ ≤ d := by
    rw [norm_mul]
    exact (mul_le_mul hδ h₃ (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hc.ne')
  change ‖1+(1-δ)*a‖ ≤ Real.exp (t.re + ε)
  rw [show 1+(1-δ)*a = 1+a-δ*a by ring, Real.exp_add]
  refine (norm_sub_le ..).trans ((add_le_add ha h₄).trans ?_)
  have h₅ := mul_le_mul_of_nonneg_right h₂ he.le
  have h₆ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε) (Real.exp_pos t.re).le
  unfold d
  linarith

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.deformed_exp
