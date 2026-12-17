import UpTensorScoreUpper
import UpPolarReflected
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {A S L P : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype L] [Nonempty L]
    (child : ℕ → S → S → S → Prop)
    (step : S → P → A → ℝ) (p : S → L → (P → A) → ℝ)
    (f : S → L → ((P → A) → ℝ) → ℝ)
    (D : ℝ) (i : ℕ) (x : S) (ε : ℝ)

def Extension (Δ : L → ℝ) : Prop := ∃ y z, child i x y z ∧
  (𝔼 l, (Δ l - Fintype.card A *
    ((f z l (depth D (step z)) - f y l (depth D (step y))) -
     (price (p z l) (depth D (step z)) - price (p y l) (depth D (step y)))))) ≤ ε

theorem Extension.bound {Δ : L → ℝ} (e : Extension child step p f D i x ε Δ)
    {η ρ : ℝ} (hs : ∀ y z, child i x y z → score step p f D z ≤ score step p f D y + η + ρ) :
    (𝔼 l, Δ l) ≤ Fintype.card A*(η+ρ) + ε := by
  obtain ⟨y,z,hy,h⟩ := e
  have hh := hs y z hy
  unfold score discrepancy at hh
  simp only [expect_sub_distrib,← mul_expect] at h hh
  linarith only [h,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]

variable {σ : Type} [Fintype σ] [Nonempty σ] {n : ℕ} {H : ℝ}
    {M : σ → Type} (allow : ∀ s, M s → Prop)
    (g J : ∀ s, M s → L → Fin n → ℝ) (I : ∀ s, M s → L → (Fin n → ℝ) → ℝ)

theorem select_extension {η ρ ξ : ℝ}
    (hs : ∀ y z, child i x y z → score step p f D z ≤ score step p f D y + η + ρ)
    (hH : 0 ≤ H) (he : 0 ≤ ξ) (hξ : Fintype.card A*(η+ρ) + ε ≤ ξ)
    (hc : ∀ s m, allow s m → ∀ l, ConcaveOn ℝ (orderedBox n H)
      (fun h => mainBill h (g s m l) (J s m l) - I s m l h))
    (hu : ∀ s m, allow s m → ∀ h ∈ orderedBox n H,
      Extension child step p f D i x ε (fun l => I s m l h - mainBill h (g s m l) (J s m l)))
    (hr : ∀ m : ∀ s, M s, (∀ s, allow s (m s)) →
      (∀ Δ, Extension child step p f D i x ε Δ → (𝔼 l, Δ l) ≤ ξ) →
      Nonempty (Reflected (fun s => g s (m s)) (fun s => J s (m s))
        (fun s l => I s (m s) l (innerPoint n H)) H ξ)) :
    ∃ s, ∀ m, allow s m → ∀ h ∈ orderedBox n H,
      |(𝔼 l, mainBill h (g s m l) (J s m l)) - (𝔼 l, I s m l h)| ≤ 2*(n+2:ℝ)*(6*ξ) := by
  have hbound (Δ) (e : Extension child step p f D i x ε Δ) : (𝔼 l, Δ l) ≤ ξ :=
    (e.bound child step p f D i x ε hs).trans hξ
  refine reflected_selection allow g J I hH he hc ?_ (fun m hm => hr m hm hbound)
  intro s m hm h hh
  have ha := hbound _ (hu s m hm h hh)
  rw [expect_sub_distrib] at ha
  linarith

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.select_extension
