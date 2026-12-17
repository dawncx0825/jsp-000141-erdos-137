import UpPieces
import UpScaleBand

namespace Erdos137.Up.Mesh
open Erdos137.Shift Finset NumberField Erdos137.Price Erdos137.Relative.Joint
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ} [NeZero M]
    {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (m : Mesh t) (W : Actual E)
    (hn : Nonempty (m.Marked W)) {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (h : ∀ σ, knots 1 t (W σ) ⊆ m.s)
    (hb : ∀ σ u, 0 < u → (W σ).eval u = 0 ∨ (W σ).eval u = 1)

include h hb in
theorem paid_width :
    (m.pieces W hn (mul_pos hc hk)).width κ = (packet hζ 1 t W).R / c := by
  rw [Pieces.width_eq]
  let f := fun (_ : Gal(E/ℚ)) (x : ↥m.s) => ((m.band x).scale (c*κ) (mul_pos hc hk)).width
  have hl := m.list_sum W f
  change κ * (∑ i, f (m.listMap W i).1 (m.listMap W i).2.val) = _
  rw [hl]
  unfold f
  rw [m.active_rank hζ W h hb]
  field_simp

include h hb in
theorem paid_length :
    (∑ i, ((m.pieces W hn (mul_pos hc hk)).band i).len) = (packet hζ 1 t W).B := by
  let f := fun (_ : Gal(E/ℚ)) (x : ↥m.s) => ((m.band x).scale (c*κ) (mul_pos hc hk)).len
  exact (m.list_sum W f).trans (m.active_log hζ W h hb _ _)

variable [IsTotallyComplex E]
include h hb in
theorem paid_arch (ht : 1 ≤ t) :
    let J := m.pieces W hn (mul_pos hc hk)
    J.arch κ = (packet hζ 1 t W).A/c + archConstant * J.width κ/2 := by
  intro J
  have hp := meanArch_pieces J (mul_pos hc hk) (m.pieces_fit W hn (mul_pos hc hk))
  have ha := same_arch ht _ W (m.pieces_eval W hn (mul_pos hc hk) h hb)
  rw [ha,scale_arch J hc κ,scale_width J κ c] at hp
  change J.arch κ = meanArch 1 t W W / 2 / c + archConstant * J.width κ / 2
  rw [hp]
  field_simp
  ring

include h hb in
theorem nominal (ht : 1 ≤ t) (A : ℝ) :
    let J := m.pieces W hn (mul_pos hc hk)
    let p := packet hζ 1 t W
    J.arch κ + J.width κ * (A - archConstant/2) = c⁻¹ * (p.R*A+p.A) := by
  intro J p
  rw [show J.arch κ = _ from m.paid_arch hζ W hn hk hc h hb ht,
    show J.width κ = _ from m.paid_width hζ W hn hk hc h hb]
  dsimp only [p]
  ring

include h hb in
theorem missing (he : ¬Nonempty (m.Marked W)) (ht : 1 ≤ t) :
    (packet hζ 1 t W).R = 0 ∧ (packet hζ 1 t W).A = 0 := by
  have he' (σ : Gal(E/ℚ)) : m.active W σ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨σ,⟨x,hx⟩⟩
  have hm (σ : Gal(E/ℚ)) (u : ℝ) (hu : 1 ≤ u) (hx : u < t) : (W σ).eval u = 0 := by
    obtain ⟨x,hx⟩ := m.covered hu hx
    rw [m.stable _ (h σ) x.property hx.1 hx.2]
    rcases hb σ x (m.band x).pos with h'|h'
    · exact h'
    have hz : x ∈ m.active W σ := mem_filter.mpr ⟨mem_univ _,h'⟩
    rw [he'] at hz
    contradiction
  constructor
  · have hr := m.active_rank hζ W h hb 1 one_pos
    simpa only [he',sum_empty,sum_const_zero,div_one] using hr.symm
  · have hend (σ : Gal(E/ℚ)) (f : ℝ → ℝ) : (W σ).ends 1 t f = 0 := by
      obtain ⟨y,hy⟩ := ends_grid ht m.s (fun x hx => ⟨m.ge x hx,(m.lt _ hx).trans_le (m.top _ hx)⟩)
      rw [hy (W σ) (h σ)]
      exact sum_eq_zero fun x hx => by rw [hm σ x (m.ge x hx) ((m.lt _ hx).trans_le (m.top _ hx)),zero_mul]
    simp [packet,meanArch,galArch,Pair.kernel,hend]

include h hb in
theorem nominal_leaf (ht : 1 ≤ t) (A : ℝ) :
    let p := packet hζ 1 t W
    (p.R = 0 ∧ p.A = 0) ∨
    ∃ J : Pieces E, Fits J (c*κ) 1 t ∧
      (∀ g u, 1 ≤ u → u < t → (bundle J (mul_pos hc hk) (fun _ => 1) g).eval u = (W g).eval u) ∧
      (∑ i, (J.band i).len) = p.B ∧ J.width κ = p.R/c ∧
      J.arch κ + J.width κ * (A-archConstant/2) = c⁻¹ * (p.R*A+p.A) := by
  by_cases hn' : Nonempty (m.Marked W)
  · exact Or.inr ⟨m.pieces W hn' (mul_pos hc hk),m.pieces_fit W hn' _,
      m.pieces_eval W hn' _ h hb,m.paid_length hζ W hn' hk hc h hb,
      m.paid_width hζ W hn' hk hc h hb,m.nominal hζ W hn' hk hc h hb ht A⟩
  exact Or.inl (m.missing hζ W h hb hn' ht)

end
end Erdos137.Up.Mesh
#print axioms Erdos137.Up.Mesh.nominal
#print axioms Erdos137.Up.Mesh.nominal_leaf
