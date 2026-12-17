import UpActualCost

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

theorem paid (ht : 1 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ y : I → Parts X Z → ℝ,
    ∀ {J : Type} [Fintype J] [Nonempty J] {κ ω₀ : ℝ} (hk : 0 < κ)
      (hw : 0 < ω₀) {b : ℕ} (hb : 0 < b)
      {S : Type} [Finite S] {a : Env S}
      {ω : MarkIndex J I X Z → ℝ} (C : ∀ i, Current E a b (ω i))
      (H : ℝ) {Y : J → I → Parts X Z → ℝ}
      (hy : ∀ j i l, 0 ≤ Y j i l) (p : Padding) (rest : Test E a)
      (W : J → ℝ) (old : J → Parts X Z → ℝ),
      (∀ j, y ≤ Y j) →
      (∀ j i l, Real.log (Y j i l) = offset hζ V fee D (W j) (old j) i l) →
      let G := nowPlan hζ V U fee D A C H p rest hk hb hy
      let scale := (Fintype.card J:ℝ)*b*ω₀
      κ*G.rest.fee + imbalance b ω₀ ω (nowRate hζ V U fee D A hk Y) ≤ δ/2*scale →
      G.budget κ loose / scale ≤
        allMarkers hζ t V fee D (𝔼 j, W j) (fun l => 𝔼 j, old j l) + δ := by
  obtain ⟨y,h⟩ := toll_mean hζ V U fee D A ht (half_pos hd)
  refine ⟨y,?_⟩
  intro J _ _ κ ω₀ hk hw b hb S _ a ω C H Y hy p rest W old hY ho G scale he
  have hs : 0 < scale := by unfold scale; positivity
  have h₁ := h Y hY hk W old ho
  have h₂ := (div_le_iff₀ hs).mpr he
  have ha := actual_payment hζ V U fee D A hk hb C H hy p rest hw
  dsimp only at ha
  unfold G scale
  rw [ha]
  exact (add_le_add h₁ h₂).trans_eq (by rw [add_assoc,add_halves])

end
end Erdos137.Up
#print axioms Erdos137.Up.paid
