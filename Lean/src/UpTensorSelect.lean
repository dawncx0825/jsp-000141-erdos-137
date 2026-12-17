import UpTensorMoment
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

variable {S : Type*} (valid : ℕ → S → Prop) (score : S → ℝ)
    (child : ℕ → S → S → S → Prop)

/-- The two successors share all data through the new marker.
Only the tested successor has nonzero increments at the new level. -/
theorem select {G : ℕ} {δ ε a b : ℝ}
    (h₀ : ∃ x, valid 0 x ∧ a ≤ score x)
    (hG : ∀ x, valid G x → score x ≤ b)
    (ha : ∀ i < G, ∀ x, valid i x → ∀ y z, child i x y z →
       valid (i+1) z ∧ score x - δ ≤ score y)
    (hgap : b < a + G*ε) :
    ∃ i < G, ∃ x, valid i x ∧ ∀ y z, child i x y z → score z ≤ score y + ε + δ := by
  by_contra! hn
  have h (i : ℕ) (hi : i ≤ G) : ∃ x, valid i x ∧ a + i*ε ≤ score x := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      obtain ⟨x,hx,hb⟩ := ih (by omega)
      obtain ⟨y,z,hc,hz⟩ := hn i hi x hx
      obtain ⟨hv,hy⟩ := ha i hi x hx y z hc
      refine ⟨z,hv,?_⟩
      push_cast
      linarith
  obtain ⟨x,hx,he⟩ := h G le_rfl
  exact hgap.not_ge (he.trans (hG x hx))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.select
