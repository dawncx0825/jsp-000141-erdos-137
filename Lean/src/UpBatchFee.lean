import UpCalibratedFee
import UpCalendar

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative.Joint Calendar Filter Real
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

theorem batch_fee (ht : 1 ≤ t) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ {J : Type} [Fintype J] [Nonempty J] {κ ω₀ : ℝ} (hk : 0 < κ)
      (hw : 0 < ω₀) {S : Type} [Finite S] {a : Env S}
      {ω : MarkIndex J I X Z → ℝ} (C : ∀ i, Current E a (batch G) (ω i))
      (H : ℝ) {Y : J → I → Parts X Z → ℝ}
      (hy : ∀ j i l, 0 ≤ Y j i l) (rest : Test E a)
      (W : J → ℝ) (old : J → Parts X Z → ℝ),
      (∀ j i l, (G:ℝ) ≤ Y j i l) →
      (∀ j i l, log (Y j i l) = offset hζ V fee D (W j) (old j) i l) →
      (∀ j i l, log (Y j i l) ≤ (G:ℝ)^m) →
      (∀ x, |ω x - ω₀| ≤ eps G*ω₀) →
      (∀ x, (C x).square ≤ (Y x.1 x.2.1 x.2.2)^2) →
      let B := nowPlan hζ V U fee D A C H (pad G) rest hk (batch_pos G) hy
      let scale := (Fintype.card J:ℝ)*batch G*ω₀
      κ*rest.fee ≤ δ/4*scale →
      B.budget κ loose / scale ≤
        allMarkers hζ t V fee D (𝔼 j, W j) (fun l => 𝔼 j, old j l) + δ := by
  obtain ⟨K,_,y,h⟩ := calibrated_fee hζ V U fee D A ht hd
  have hs : Tendsto (fun G => eps G*(1+(G:ℝ)^m)) atTop (nhds 0) := by
    simpa only [mul_add,mul_one,zero_add] using eps_zero.add (decay m)
  obtain ⟨d,hd',he⟩ := tolerances hζ V U fee D A pad (fun G => (G:ℝ)^m) eps batch K
    pad_one (pad_pow m) pad_log hs hd
  have hy₀ : ∀ᶠ G : ℕ in atTop, ∀ i l, y i l ≤ (G:ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hy₀,he,eps_zero.eventually (gt_mem_nhds zero_lt_one)] with G hG hE heps
  intro J _ _ κ ω₀ hk hw S _ a ω C H Y hy rest W old hY ho hR hdev hr B scale hrest
  have hω (x) : ω x ≤ 2*ω₀ := by
    have hl := (le_abs_self _).trans (hdev x)
    have hl' := mul_le_mul_of_nonneg_right (le_of_lt heps : eps G ≤ 1) hw.le
    linarith
  exact h hk hw (batch_pos G) C H hy (pad G) rest W old hd'.le (eps_pos G).le
    (fun j i l => (hG i l).trans (hY j i l)) ho hR hω hdev hr hE.1 hE.2 hrest

end
end Erdos137.Up
#print axioms Erdos137.Up.batch_fee
