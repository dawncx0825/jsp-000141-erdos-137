import UpMassError
import UpLeafCap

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

theorem calibrated_fee (ht : 1 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ y : I → Parts X Z → ℝ,
    ∀ {J : Type} [Fintype J] [Nonempty J] {κ ω₀ : ℝ} (hk : 0 < κ)
      (hw : 0 < ω₀) {b : ℕ} (hb : 0 < b)
      {S : Type} [Finite S] {a : Env S}
      {ω : MarkIndex J I X Z → ℝ} (C : ∀ i, Current E a b (ω i))
      (H : ℝ) {Y : J → I → Parts X Z → ℝ}
      (hy : ∀ j i l, 0 ≤ Y j i l) (p : Padding) (rest : Test E a)
      (W : J → ℝ) (old : J → Parts X Z → ℝ) {R s d : ℝ},
      0 ≤ d → 0 ≤ s → (∀ j, y ≤ Y j) →
      (∀ j i l, Real.log (Y j i l) = offset hζ V fee D (W j) (old j) i l) →
      (∀ j i l, Real.log (Y j i l) ≤ R) →
      (∀ x, ω x ≤ 2*ω₀) → (∀ x, |ω x - ω₀| ≤ s*ω₀) →
      (∀ x, (C x).square ≤ (Y x.1 x.2.1 x.2.2)^2) →
      (∀ i l (hi : live A.m (fun i => (D i).V l) i),
        edges (A.m.pieces ((D i).V l) hi (portion_pos l)) p (R+Real.log (1+(b:ℝ))/2) ≤ d) →
      rowCount I X Z * (2*d+s*(K*(1+R))) ≤ δ/4 →
      let G := nowPlan hζ V U fee D A C H p rest hk hb hy
      let scale := (Fintype.card J:ℝ)*b*ω₀
      κ*rest.fee ≤ δ/4*scale →
      G.budget κ loose / scale ≤
        allMarkers hζ t V fee D (𝔼 j, W j) (fun l => 𝔼 j, old j l) + δ := by
  obtain ⟨y,h⟩ := paid hζ V U fee D A ht hd
  obtain ⟨K,y₀,hK,h₀,hcap⟩ := leaf_cap hζ V U fee D A ht
  refine ⟨K,hK,fun i l => max (y i l) y₀,?_⟩
  intro J _ _ κ ω₀ hk hw b hb S _ a ω C H Y hy p rest W old R s d hD hs hY ho hR
  intro hω hdev hr he hc G scale hrest
  have h₁ (j i l) := (max_le_iff.mp (hY j i l)).2
  apply h hk hw hb C H hy p rest W old
    (fun j i l => (max_le_iff.mp (hY j i l)).1) ho
  have h₂ := rest_small hζ V U fee D A hk hb C H hy p rest hw hD hs hω hdev hr
    (fun j i l => rms_max (h₀.trans (h₁ j i l)) (hR j i l) b) he
    (fun x => hcap x.2.1 x.2.2 hk (h₁ x.1 x.2.1 x.2.2) (hR x.1 x.2.1 x.2.2))
  have hscale : 0 < scale := by unfold scale; positivity
  refine h₂.trans ((add_le_add hrest (mul_le_mul_of_nonneg_right hc hscale.le)).trans_eq ?_)
  change δ/4*scale + δ/4*scale = δ/2*scale
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.calibrated_fee
