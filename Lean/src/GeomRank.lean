import GeomPotential

/- Rank equal frequencies equally. Only the actual supports of U
   and L require strict comparisons. The potential then works for
   every such pair, including products between different sheets. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Finset Filter
open scoped Classical

variable {I α : Type} [Fintype I] (ν : I → ℝ) (M : ℝ)

def index (i : I) := (univ.filter fun j => ν j < ν i).card
def potential (i : I) := (index ν i : ℝ) * M
def allowance (I : Type) [Fintype I] (M : ℝ) := (Fintype.card I + 1 : ℝ) * M

theorem index_lt {i k : I} (h : ν i < ν k) : index ν i < index ν k := by
  apply Finset.card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans h⟩,?_⟩
  intro he
  exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,h⟩))).2

theorem pot_nonneg (hm : 0 ≤ M) (i : I) : 0 ≤ potential ν M i :=
  mul_nonneg (Nat.cast_nonneg _) hm

theorem pot_le (hm : 0 ≤ M) (i : I) : potential ν M i + M ≤ allowance I M := by
  unfold allowance potential
  rw [add_mul,one_mul]
  have h : index ν i ≤ Fintype.card I := card_le_univ _
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hm) le_rfl

theorem pot_step (hm : 0 ≤ M) {i k : I} (h : ν i < ν k) :
    potential ν M i + M ≤ potential ν M k := by
  have ht : (index ν i:ℝ)+1 ≤ index ν k := by exact_mod_cast index_lt ν h
  simpa only [potential,add_mul,one_mul] using mul_le_mul_of_nonneg_right ht hm

theorem allow (hm : 0 ≤ M) : M ≤ allowance I M :=
  le_mul_of_one_le_left hm (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem ranked {w : α → ℝ} {U L : Mat I} (t : Tri w U L) (hm : 0 ≤ M)
    (ha : allowance I M ≤ t.gain)
    (hu : ∀ k r, U k r ≠ 0 → k ≠ r → ν k < ν r) :
    t.Potential (potential ν M) M where
  loss := hm
  room := (allow (I := I) M hm).trans ha
  spread k i := by linarith only [pot_nonneg ν M hm k,pot_le ν M hm i,ha]
  up k r h he := pot_step ν M hm (hu k r h he)
  down r i h he := by
    have hs : t.D i + t.gain ≤ t.D r := t.lower r i h he
    linarith only [hs,pot_nonneg ν M hm i,pot_le ν M hm r,ha]

end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.ranked
