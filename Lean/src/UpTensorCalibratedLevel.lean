import UpTensorEventual
import UpTensorExtension
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A L : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype L] [Nonempty L]

variable {S : Type} (valid : ℕ → S → Prop) (child : ℕ → S → S → S → Prop)
    (step : S → I → A → ℝ) (p : S → L → (I → A) → ℝ)
    (f : S → L → ((I → A) → ℝ) → ℝ)


variable {D H M R ε δ : ℝ}

theorem calibrated_level {x : ℕ} {ρ η : ℝ} (hH : 0 < H)
    (hx : 1 ≤ (x:ℝ)) (hs : Fintype.card I = x^8)
    (hM : Fintype.card I*H ≤ M) (hB : 2*H*((x:ℝ)^2)^3 ≤ M) (hr : 0 ≤ R)
    (h₀ : ∃ y, valid 0 y)
    (ht : ∀ i ≤ x^8, ∀ y, valid i y → ∀ l,
      Bounds D (step y) (p y l) (f y l) H ((x:ℝ)^2) M R ε δ)
    (ha : ∀ i < x^8, ∀ y, valid i y → ∀ a b, child i y a b →
       valid (i+1) b ∧ step a = step y ∧ p a = p y ∧
       ∀ l, f y l (depth D (step y)) - ρ ≤ f a l (depth D (step y)))
    (hgap : 2 * remainder H ((x:ℝ)^2) M R ε δ < ((x^8:ℕ):ℝ)*η) :
    ∃ i < x^8, ∃ y, valid i y ∧
      (∀ a b, child i y a b → score step p f D b ≤ score step p f D a + η + ρ) ∧
      ∀ ξ Δ, Extension child step p f D i y ξ Δ →
        (𝔼 l, Δ l) ≤ Fintype.card A*(η+ρ) + ξ := by
  have hn : 1 ≤ (x:ℝ)^2 := by nlinarith
  have hcnt : (Fintype.card I:ℝ) ≤ ((x:ℝ)^2)^4 := by
    rw [hs,Nat.cast_pow,← pow_mul]
  obtain ⟨i,hi,y,hy,hc⟩ :=
    choose_level valid child step p f hH hn hcnt hM hB hr h₀ ht ha hgap
  exact ⟨i,hi,y,hy,hc,fun ξ _ e => e.bound child step p f D i y ξ hc⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.calibrated_level
