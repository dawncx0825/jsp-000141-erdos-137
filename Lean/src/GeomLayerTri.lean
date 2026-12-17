import GeomLayer
import GeomRank
import GeomTriangular

/- The two unit-normalized factors of a moving edge are direct sums
   over distinct collections of sheets. Diagonal normalization may
   use different factors on the two sides. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Layer
open Finset
open scoped Classical BigOperators
variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J] (e : S × I ↪ J)

theorem block_diag (M : S → Mat I) (d : ℂ) (s : S) (i : I) :
    block e M d (e (s,i)) (e (s,i)) = M s i i := by
  rw [block_at]
  simp [e.injective.eq_iff]

theorem nonzero {M : S → Mat I} (h : ∀ s i, M s i i ≠ 0) (k : J) :
    block e M 1 k k ≠ 0 := by
  rcases row_cases e k with ⟨s,i,rfl⟩ | hk
  · rw [block_diag]
    exact h s i
  simp [block_idle e M _ hk]

theorem off_block {M : S → Mat I} {d : ℂ} {k r : J}
    (hk : block e M d k r ≠ 0) (hne : k ≠ r) :
    ∃ s i j, k = e (s,i) ∧ r = e (s,j) ∧ M s i j ≠ 0 ∧ i ≠ j := by
  rcases row_cases e k with ⟨s,i,rfl⟩ | hi
  · rw [block_at] at hk
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hk
    by_cases h : r = e (s,j)
    · rw [ite_eq_left h] at hj
      exact ⟨s,i,j,rfl,h,hj,fun h' => hne (h' ▸ h.symm)⟩
    exact False.elim (hj (ite_eq_right h))
  exact False.elim (hk (by simp [block_idle e M _ hi,hne]))

structure Order (ν : J → ℝ) (U L : Mat J) : Prop where
  up : ∀ k r, U k r ≠ 0 → k ≠ r → ν k < ν r
  down : ∀ r i, L r i ≠ 0 → i ≠ r → ν i < ν r
  diagU : ∀ k, U k k ≠ 0
  diagL : ∀ i, L i i ≠ 0

namespace Order
variable {ν : J → ℝ} {U L : Mat J} (h : Order ν U L) {α : Type}
  {w : α → ℝ} {M : ℝ} {coord : J → α}

structure Weights (ν : J → ℝ) (w : α → ℝ) (coord : J → α) (M : ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  loss : 0 ≤ M
  large : ∀ i, Node.allowance J M ≤ w (coord i)
  inc : ∀ i j, ν i < ν j → w (coord i) + Node.allowance J M ≤ w (coord j)

def tri (h : Order ν U L) (hw : Weights ν w coord M) : Node.Tri w U L where
  coord := coord
  factor i := (U i i * L i i)⁻¹
  gain := Node.allowance J M
  nonneg := hw.nonneg
  gain_pos := hw.loss.trans (Node.allow M hw.loss)
  large := hw.large
  upper k r hm hn := hw.inc k r (h.up k r hm hn)
  lower r i hm hn := hw.inc i r (h.down r i hm hn)
  diag i := by field_simp [h.diagU i,h.diagL i]

theorem potential (hw : Weights ν w coord M) :
    (h.tri hw).Potential (Node.potential ν M) M :=
  Node.ranked ν M (h.tri hw) hw.loss le_rfl h.up

end Order
end Erdos137.Relative.Hermite.Layer
#print axioms Erdos137.Relative.Hermite.Layer.off_block
#print axioms Erdos137.Relative.Hermite.Layer.Order.potential
