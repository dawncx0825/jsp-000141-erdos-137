import ScalarShare

/- One cutoff for all clusters and all operations. Each atom is a
single leaf self-energy or a fixed core pairing. The pointwise bound
for mixed edges need only hold on the allowed cutoff set. -/
namespace Erdos137.Scalar.Sink
open MeasureTheory Filter Topology Finset
noncomputable section
variable {A T I J S X U : Type} {atom : A → T → ℝ}
  [Fintype S] [Fintype J]

structure Item (atom : A → T → ℝ) (S J X : Type) [Fintype S] [Fintype J] where
  book : Book atom J S
  R : Request S J X
  D : Request S J X
  Z : D.Z = R.Z
  ext : D.D = R.D

namespace Item
variable (L : Item atom S J X)

def cost (m w k : ℕ) (t : T) := L.book.bill L.R L.D m w k t
def base (w k : ℕ) := L.book.coreBill L.R L.D w k

theorem charge (m w k : ℕ) : Charge atom (L.cost m w k) (L.base w k) :=
  L.book.bill_charge L.R L.D m w k

theorem base_le (w k : ℕ) {c : ℝ} (hc : L.book.CoreBound c) :
    L.base w k ≤ 2*L.R.Z*c + 6*k*(c*w^2) := L.book.bill_le _ _ _ _ hc

end Item

/-- Signed finite errors may be shared with other parts of the same
packet construction. This allows a single cutoff for all costs. -/
theorem common_total [MeasurableSpace T] (μ : U → Measure T) (F : Filter U) [F.NeBot]
    [∀ u, IsProbabilityMeasure (μ u)]
    (hi : ∀ a, ∀ᶠ u in F, Integrable (atom a) (μ u))
    (ht : ∀ a, Tendsto (fun u => ∫ t, atom a t ∂μ u) F (𝓝 0))
    (s : Finset I) (cost : I → T → ℝ) (base : I → ℝ)
    (hc : ∀ i ∈ s, Charge atom (cost i) (base i))
    (edge : I → T → ℝ) (bound : I → ℝ)
    (P : T → Prop) (hp : ∀ᶠ u in F, ∀ᵐ t ∂μ u, P t)
    (he : ∀ t, P t → ∀ i ∈ s, base i + edge i t ≤ bound i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, P t ∧ (∑ i ∈ s, (cost i t + edge i t)) < (∑ i ∈ s, bound i) + ε := by
  have hs := charge_sum s cost base hc
  obtain ⟨t,hp',hs'⟩ := common_cutoff atom μ F hi ht hs hε hp
  have hmain := sum_le_sum (he t hp')
  rw [sum_add_distrib] at hmain
  refine ⟨t,hp',?_⟩
  rw [sum_add_distrib]
  dsimp at hs'
  linarith

theorem all_items [MeasurableSpace T] (μ : U → Measure T) (F : Filter U) [F.NeBot]
    [∀ u, IsProbabilityMeasure (μ u)]
    (hi : ∀ a, ∀ᶠ u in F, Integrable (atom a) (μ u))
    (ht : ∀ a, Tendsto (fun u => ∫ t, atom a t ∂μ u) F (𝓝 0))
    (s : Finset I) (L : I → Item atom S J X) (Z m w k : ℕ)
    (hZ : ∀ i ∈ s, (L i).R.Z = Z)
    (c δ : ℝ) (hc : ∀ i ∈ s, (L i).book.CoreBound c)
    (edge : I → T → ℝ) (P : T → Prop) (hp : ∀ᶠ u in F, ∀ᵐ t ∂μ u, P t)
    (he : ∀ t, P t → ∀ i ∈ s, edge i t ≤ 5*(Z:ℝ)^2*δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, P t ∧ (∑ i ∈ s, ((L i).cost m w k t + edge i t)) <
      s.card*(2*(Z:ℝ)*c + 6*k*(c*w^2) + 5*(Z:ℝ)^2*δ) + ε := by
  have hstep (t : T) (h : P t) (i : I) (hmem : i ∈ s) :
      (L i).base w k + edge i t ≤ 2*(Z:ℝ)*c + 6*k*(c*w^2) + 5*(Z:ℝ)^2*δ := by
    have h0 := (L i).base_le w k (hc i hmem)
    rw [hZ i hmem] at h0
    exact add_le_add h0 (he t h i hmem)
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    common_total μ F hi ht s (fun i => (L i).cost m w k) (fun i => (L i).base w k)
      (fun i _ => (L i).charge m w k) edge (fun _ =>
        2*(Z:ℝ)*c + 6*k*(c*w^2) + 5*(Z:ℝ)^2*δ) P hp hstep hε

end
end Erdos137.Scalar.Sink
