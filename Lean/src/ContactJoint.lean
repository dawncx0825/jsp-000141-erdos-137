import ContactLayer

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {ι : F →+* E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} {B : ShiftedJet P (m,φ) c d x} (A : Along ι P Q)

/-- The change from the common parameter to a single generator recovers one
full row of distinct-lift contacts. This uses no choice of an integral basis. -/
theorem parameter_adjust (hF : Module.finrank ℚ F = 2)
    (σ : fiber ι φ) {q z : Q.R} (hz : A.factor m φ * q = Q.eta (m,σ.val)*z) :
    (Q.ev (m,σ.val) z = 0 ↔ Q.ev (m,σ.val) q = 0) ∧
    (Q.ev (m,σ.val) z ≠ 0 →
      Scalar.price (Q.ev (m,σ.val) q) + liftCut Q m σ (univ.erase σ) ≤
        Scalar.price (Q.ev (m,σ.val) z)) := by
  obtain ⟨r,hr⟩ := (Q.ker ..).mp (A.zero m (mem_fiber.mp σ.property))
  obtain ⟨hn,hp⟩ := parameter_price A hF σ hr
  rw [hr,mul_assoc] at hz
  have he := (mul_cancel_left_mem_nonZeroDivisors (Q.eta_regular _)).mp hz
  rw [← he,map_mul]
  refine ⟨by simp [hn],fun ht => ?_⟩
  rw [Scalar.price_mul hn (right_ne_zero_of_mul ht),add_comm]
  exact add_le_add hp le_rfl

theorem ShiftedJet.Realizes.second_layer (h : B.Realizes u b) (hc : ComparableTeich P)
    (hF : Module.finrank ℚ F = 2) (σ : fiber ι φ) (S : Finset (fiber ι φ))
    (a a' z : Q.R)
    (he : B.liftedRow A a a' = Q.eta (m,σ.val)*z)
    (hn : Q.ev (m,σ.val) z ≠ 0)
    (hz : ∀ τ : E →+* ℂ_[p], τ.comp ι = φ → Q.ev (m,τ) (B.liftedRow A a a') = 0)
    (hz₂ : ∀ τ ∈ S, Q.eta (m,τ.val)^2 ∣ B.liftedRow A a a') :
    B.L + secondValue u b x - firstValue u x + liftCut Q m σ S +
      liftCut Q m σ (univ.erase σ) ≤ Scalar.price (Q.ev (m,σ.val) z) := by
  obtain ⟨q,hq⟩ := B.common_quotient A hF a a' hz
  obtain ⟨h0,hp⟩ := parameter_adjust A hF σ (hq.symm.trans he)
  apply le_trans _ (hp hn)
  apply add_le_add _ le_rfl
  apply h.next_common A hc hF σ S _ _ q hq (mt h0.mpr hn)
  intro τ hτ
  obtain ⟨w,hw⟩ := hz₂ τ hτ
  rw [sq,mul_assoc] at hw
  apply (parameter_adjust A hF τ (hq.symm.trans hw)).1.mp
  rw [map_mul,Q.ev_eta_self,zero_mul]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.Realizes.second_layer
