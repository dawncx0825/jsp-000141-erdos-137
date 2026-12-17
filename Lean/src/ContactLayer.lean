import ContactLift
import ContactSecond

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {ι : F →+* E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} {B : ShiftedJet P (m,φ) c d x} (A : Along ι P Q)

namespace ShiftedJet

theorem Realizes.price_first (h : B.Realizes u b) {D : P.R}
    (hD : ‖P.ev (m,φ) D‖ = rowNorm P (m,φ) B.U B.V) :
    Scalar.price (P.ev (m,φ) D) = B.L + firstValue u x := by
  rw [Scalar.price,hD,B.first_exact.unique h.1,
    log_mul (exp_pos _).ne' (rowSize_pos _ _).ne',log_exp,firstValue]
  ring

theorem Realizes.price_second (h : B.Realizes u b) (hc : ComparableTeich P)
    {D H : P.R} (hD : ‖P.ev (m,φ) D‖ = rowNorm P (m,φ) B.U B.V)
    (hH : ‖P.ev (m,φ) H‖ = max (‖P.ev (m,φ) D‖^2) (‖P.ev (m,φ) B.U‖ * ‖P.ev (m,φ) B.Z‖)) :
    Scalar.price (P.ev (m,φ) H) = 2*B.L + secondValue u b x := by
  rw [Scalar.price,hH,hD,(B.second_exact hc).unique h.2,
    log_mul (pow_pos (exp_pos _) 2).ne'
      (lt_of_lt_of_le (pow_pos (rowSize_pos _ _) 2) (le_max_left _ _)).ne',
    log_pow,log_exp,secondValue]
  push_cast
  ring

theorem Realizes.first_layer (h : B.Realizes u b) (hc : ComparableTeich P)
    (σ : fiber ι φ) (S : Finset (fiber ι φ)) (a a' : Q.R)
    (hn : Q.ev (m,σ.val) (B.liftedRow A a a') ≠ 0)
    (hz : ∀ τ ∈ S, Q.ev (m,τ.val) (B.liftedRow A a a') = 0) :
    B.L + firstValue u x + liftCut Q m σ S ≤
      Scalar.price (Q.ev (m,σ.val) (B.liftedRow A a a')) := by
  obtain ⟨D,_,hD,hU,hV,_⟩ := B.common hc
  obtain ⟨z,hz'⟩ := B.first_shared A hU hV a a'
  rw [hz' σ (mem_fiber.mp σ.property)] at hn ⊢
  rw [Scalar.price_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),h.price_first hD]
  refine add_le_add le_rfl (lift_price Q m σ S z (right_ne_zero_of_mul hn) ?_)
  intro τ hτ
  have ht := hz τ hτ
  rw [hz' τ (mem_fiber.mp τ.property)] at ht
  exact (mul_eq_zero.mp ht).resolve_left (left_ne_zero_of_mul hn)

theorem Realizes.next_common (h : B.Realizes u b) (hc : ComparableTeich P)
    (hF : Module.finrank ℚ F = 2) (σ : fiber ι φ) (S : Finset (fiber ι φ))
    (a a' q : Q.R) (he : B.liftedRow A a a' = A.factor m φ * q)
    (hn : Q.ev (m,σ.val) q ≠ 0) (hz : ∀ τ ∈ S, Q.ev (m,τ.val) q = 0) :
    B.L + secondValue u b x - firstValue u x + liftCut Q m σ S ≤
      Scalar.price (Q.ev (m,σ.val) q) := by
  obtain ⟨D,ht,hD,hU,hV,hDV⟩ := B.common hc
  have hd : P.ev (m,φ) D ≠ 0 := norm_pos_iff.mp (hD.symm ▸ B.norm_pos)
  obtain ⟨H,T,hT,hH,hHd,hHu⟩ := B.commonSecond hc ht
  obtain ⟨w,hw⟩ := B.second_shared A hF hd hU hV hDV hT hHd hHu a a' q he
  have e := hw σ (mem_fiber.mp σ.property)
  have hr := mul_ne_zero hd hn
  rw [e] at hr
  have hc' : liftCut Q m σ S ≤ Scalar.price (Q.ev (m,σ.val) w) := by
    refine lift_price Q m σ S w (right_ne_zero_of_mul hr) ?_
    intro τ hτ
    have ee := (hw τ (mem_fiber.mp τ.property)).symm
    rw [hz τ hτ,mul_zero] at ee
    exact (mul_eq_zero.mp ee).resolve_left (left_ne_zero_of_mul hr)
  have hh := congrArg Scalar.price e
  rw [Scalar.price_mul hd hn, Scalar.price_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),
    h.price_first hD,h.price_second hc hD hH] at hh
  linarith

end ShiftedJet
end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.Realizes.next_common
