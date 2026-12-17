import UpPolarSimplex
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {H ε : ℝ} {α : Type} [Fintype α] [Nonempty α]

theorem polar_interior {f : (Fin n → ℝ) → ℝ} (hf : ConcaveOn ℝ (orderedBox n H) f)
    (hH : 0 ≤ H) (he : 0 ≤ ε) (hl : ∀ y ∈ orderedBox n H, -ε ≤ f y)
    (hu : f (innerPoint n H) ≤ ε) {x : Fin n → ℝ} (hx : x ∈ orderedBox n H) :
    |f x| ≤ 2*(n+2:ℝ)*ε := by
  obtain ⟨y,hy,h⟩ := center_split hH hx
  have ha : 0 < (n+2:ℝ) := by positivity
  have hb : 0 ≤ 1 - (n+2:ℝ)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hv := hf.2 hx hy (inv_pos.mpr ha).le hb (by ring)
  rw [← h,smul_eq_mul,smul_eq_mul] at hv
  apply abs_le.mpr
  constructor
  · nlinarith [hl x hx, Nat.cast_nonneg (α:=ℝ) n]
  have ht : (n+2:ℝ)⁻¹ * f x ≤ 2 * ε := by
    linarith only [hu,hv,mul_le_mul_of_nonneg_left (hl y hy) hb,
      mul_nonneg (inv_pos.mpr ha).le he]
  rw [inv_mul_le_iff₀ ha] at ht
  linarith

theorem select_candidate {M : α → Type} (allow : ∀ i, M i → Prop)
    (D : ∀ i, M i → (Fin n → ℝ) → ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ ε)
    (hc : ∀ i m, allow i m → ConcaveOn ℝ (orderedBox n H) (D i m))
    (hl : ∀ i m, allow i m → ∀ y ∈ orderedBox n H, -ε ≤ D i m y)
    (ha : ∀ m : ∀ i, M i, (∀ i, allow i (m i)) →
      (𝔼 i, D i (m i) (innerPoint n H)) ≤ ε) :
    ∃ i, ∀ m, allow i m → ∀ y ∈ orderedBox n H, |D i m y| ≤ 2*(n+2:ℝ)*ε := by
  have hp : ∃ i, ∀ m, allow i m → D i m (innerPoint n H) ≤ ε := by
    by_contra! h
    choose m hm hm' using h
    have h' := ha m hm
    have ht : (𝔼 _i : α, ε) < 𝔼 i, D i (m i) (innerPoint n H) := by
      simp only [Finset.expect,smul_eq_mul]
      exact mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty univ_nonempty
        (fun i _ => hm' i)) (by positivity)
    rw [expect_const univ_nonempty] at ht
    exact ht.not_ge h'
  obtain ⟨i,hi⟩ := hp
  exact ⟨i,fun m hm _ hx =>
    polar_interior (hc i m hm) hH he (hl i m hm) (hi m hm) hx⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.select_candidate
