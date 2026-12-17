import UpPhasePoly
import UpPhaseDeform
namespace Erdos137.Relative.Hermite
open Finset Filter MvPolynomial
open scoped Classical
noncomputable section
variable {X α : Type} [TopologicalSpace X] (z : X → α → ℂ)

variable {A : Type} [CommRing A] {z} {f : X → ℂ}

theorem PolyLimit.center (hf : PolyLimit z f) (a : X) (ha : z a = 0) (h0 : f a = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : MvPolynomial α ℂ, eval (fun _ => 0) P = 0 ∧
      ∀ x, ‖eval (z x) P - f x‖ < ε := by
  obtain ⟨P,hP⟩ := hf _ (half_pos he)
  refine ⟨P - C (eval (z a) P),by rw [map_sub,eval_C,ha]; exact sub_self _,fun x => ?_⟩
  have hh := hP a
  rw [h0,sub_zero] at hh
  rw [map_sub,eval_C,sub_right_comm]
  exact (norm_sub_le ..).trans_lt ((add_lt_add (hP x) hh).trans_eq (add_halves ε))

theorem PolyLimit.price (hf : PolyLimit z f) (a : X) (ha : z a = 0) (h0 : f a = 0)
    (σ : A →+* ℂ) (hd : DenseRange σ)
    (r : α → ℝ) (hz : ∀ x i, ‖z x i‖ ≤ r i) {ε : ℝ} (he : 0 < ε) :
    ∃ (Q : MvPolynomial α A) (η : ℝ), Q.constantCoeff = 0 ∧ 0 < η ∧
      ∀ x, ∀ δ : ℂ, ‖δ‖ ≤ η →
        ‖1 + (1-δ)*eval₂Hom σ (z x) Q‖ ≤ Real.exp ((f x).re + ε) := by
  obtain ⟨P,hP,h⟩ := hf.center a ha h0 (half_pos he)
  obtain ⟨Q,η,hQ,hη,hq⟩ := deformed_exp σ hd r
    (fun i => (norm_nonneg _).trans (hz a i)) P hP (half_pos he)
  refine ⟨Q,η,hQ,hη,fun x δ hδ => (hq _ (hz x) δ hδ).trans (Real.exp_le_exp.mpr ?_)⟩
  have ht := (Complex.re_le_norm _).trans (h x).le
  rw [Complex.sub_re] at ht
  linarith

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.PolyLimit.price
