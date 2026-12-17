import UpTensorPriceChange
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X γ : Type} [Fintype X] [Fintype γ] [Nonempty γ] {n : ℕ}
    (E : γ × Fin n ≃ X) (p p₀ d d₀ : X → ℝ)


variable {L : Type} [Fintype L] [Nonempty L]

theorem selected_upper (h : Fin n → ℝ) (g J : L → Fin n → ℝ)
    (p₁ p₂ : L → X → ℝ) (f₁ f₂ I : L → ℝ) {err : ℝ}
    (hp : ∀ l, (n:ℝ)*(price (p₁ l) d - price (p₂ l) d₀) = mainBill h (g l) (J l))
    (hf : ∀ l, I l = (n:ℝ)*(f₁ l - f₂ l))
    (hc : (𝔼 l, (f₁ l - price (p₁ l) d)) ≤ (𝔼 l, (f₂ l - price (p₂ l) d₀)) + err) :
    (𝔼 l, I l) ≤ (𝔼 l, mainBill h (g l) (J l)) + (n:ℝ)*err := by
  simp only [hf,← hp,← mul_expect,expect_sub_distrib] at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n)]

variable {A S : Type} [Fintype A] [Nonempty A] {P : Type} [Fintype P]
    (step : S → P → A → ℝ) (p₃ : S → L → (P → A) → ℝ)
    (f : S → L → ((P → A) → ℝ) → ℝ)

theorem score_upper (D : ℝ) (y z : S) (h : Fin n → ℝ) (g J : L → Fin n → ℝ)
    (I : L → ℝ) {η ρ : ℝ}
    (hp : ∀ l, (n:ℝ)*(price (p₃ z l) (depth D (step z)) - price (p₃ y l) (depth D (step y))) =
      mainBill h (g l) (J l))
    (hf : ∀ l, I l = (n:ℝ)*(f z l (depth D (step z)) - f y l (depth D (step y))))
    (hc : score step p₃ f D z ≤ score step p₃ f D y + η + ρ) :
    (𝔼 l, I l) ≤ (𝔼 l, mainBill h (g l) (J l)) + (n:ℝ)*(η+ρ) := by
  rw [add_assoc] at hc
  exact selected_upper _ _ h g J (p₃ z) (p₃ y) (fun l => f z l (depth D (step z)))
    (fun l => f y l (depth D (step y))) I hp hf hc

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.score_upper
