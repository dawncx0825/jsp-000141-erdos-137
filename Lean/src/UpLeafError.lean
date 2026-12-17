import UpPayment
import UpLoose

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Price Erdos137.Relative.Joint NumberField Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (m : Mesh t) (W : Actual E) {c : ℝ} (hc : 0 < c)
  (h : ∀ σ, knots 1 t (W σ) ⊆ m.s)
  (hb : ∀ σ u, 0 < u → (W σ).eval u = 0 ∨ (W σ).eval u = 1)

def leafToll {κ : ℝ} (hk : 0 < κ) (Y : ℝ) :=
  if hn : Nonempty (m.Marked W) then
    let J := m.pieces W hn (mul_pos hc hk)
    J.arch κ + J.width κ * loose J.N Y
  else 0

def remainderFee (c Y : ℝ) :=
  (packet hζ 1 t W).R / c * (loose (Fintype.card (m.Marked W)) Y - log Y)

include h hb in
theorem leafToll_eq (ht : 1 ≤ t) {κ : ℝ} (hk : 0 < κ) (Y : ℝ) :
    let p := packet hζ 1 t W
    leafToll m W hc hk Y =
      c⁻¹*(p.R*(log Y+archConstant/2)+p.A) + remainderFee hζ m W c Y := by
  intro p
  unfold leafToll remainderFee
  by_cases hn : Nonempty (m.Marked W)
  · rw [dite_eq_left hn]
    let J := m.pieces W hn (mul_pos hc hk)
    change J.arch κ + J.width κ * loose (Fintype.card (m.Marked W)) Y = _
    have hx := m.nominal hζ W hn hk hc h hb ht (log Y + archConstant/2)
    change J.arch κ + J.width κ * _ = _ at hx
    rw [← hx,← show J.width κ = _ from m.paid_width hζ W hn hk hc h hb]
    ring
  · obtain ⟨hr,ha⟩ := m.missing hζ W h hb hn ht
    rw [dite_eq_right hn]
    simp [p,hr,ha]

theorem fee_limit (c : ℝ) : Tendsto (remainderFee hζ m W c) atTop (𝓝 0) := by
  unfold remainderFee
  simpa only [mul_zero] using (loose_limit (Fintype.card (m.Marked W))).const_mul
    ((packet hζ 1 t W).R / c)

include h hb in
theorem sharp_leaf (ht : 1 ≤ t) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y in atTop, ∀ {κ : ℝ} (hk : 0 < κ) (e D width old : ℝ),
    let p := packet hζ 1 t W
    log Y = c*width + (old+p.B)/e + D/2 - archConstant/2 →
    leafToll m W hc hk Y ≤ marker e D c width old p + δ := by
  filter_upwards [(fee_limit hζ m W c).eventually (gt_mem_nhds hδ)] with Y hY
  intro κ hk e D width old p he
  rw [leafToll_eq hζ m W hc h hb ht hk,he,sub_add_cancel]
  exact add_le_add le_rfl (le_of_lt hY)

end
end Erdos137.Up
#print axioms Erdos137.Up.sharp_leaf
