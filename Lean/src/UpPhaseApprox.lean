import UpPhaseTaylor
import GeomNodeApprox
import GeomNodeAffine
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.Gauss MvPolynomial Finset Erdos137.Phase
open scoped Classical
noncomputable section
variable {α A : Type} [CommRing A] (σ : A →+* ℂ) (hd : DenseRange σ)
  (r : α → ℝ) (hr : ∀ i, 0 ≤ r i) (P : MvPolynomial α ℂ)
  (h0 : MvPolynomial.eval (fun _ => 0) P = 0)
  {ε : ℝ} (he : 0 < ε)

theorem exp_box :
    ∃ B : ℝ, ∀ z : α → ℂ, (∀ i, ‖z i‖ ≤ r i) → ‖eval z P‖ ≤ B := by
  refine ⟨∑ d ∈ P.support, mon d r * ‖P.coeff d‖,fun z hz => ?_⟩
  rw [expand_eval P z (s:=P.support) Subset.rfl]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (mon_le r z hz d) (norm_nonneg _)

include hd hr h0 he in
theorem approximate_exp :
    ∃ Q : MvPolynomial α A, Q.constantCoeff = 0 ∧
      ∀ z : α → ℂ, (∀ i, ‖z i‖ ≤ r i) →
        ‖1 + eval₂Hom σ z Q - Complex.exp (eval z P)‖ < ε := by
  obtain ⟨B,hB⟩ := exp_box r P
  obtain ⟨n,hn,ht⟩ := (taylor_uniform B (half_pos he)).exists
  obtain ⟨Q,hQ,h⟩ := approximate_poly σ hd r hr (approxExp P n) (half_pos he)
  refine ⟨Q,?_,fun z hz => ?_⟩
  · have hc : (approxExp P n).constantCoeff = 0 := by
      rw [← eval_zero',eval_approxExp,h0,zero_exp hn,sub_self]
    by_contra hne
    exact (mem_support_iff.mp (hQ (mem_support_iff.mpr (show Q.coeff 0 ≠ 0 from hne)))) hc
  · have h₁ := h z hz
    rw [eval_approxExp] at h₁
    have h₂ := ht _ (hB z hz)
    rw [norm_sub_rev] at h₂
    rw [show 1 + eval₂Hom σ z Q - Complex.exp (eval z P) =
      eval₂Hom σ z Q - (taylor n (eval z P)-1) +
        (taylor n (eval z P) - Complex.exp (eval z P)) by ring]
    exact (norm_add_le ..).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.approximate_exp
