import UpGrid
import UpBlock

namespace Erdos137.Up
open Erdos137.Shift Finset
open scoped Classical
noncomputable section

variable {a b c d : ℝ} {I : Type} [Fintype I]
def region (a b : ℝ) (V : I → JumpTest) := univ.biUnion (knots a b ∘ V)

lemma region_subset (a b : ℝ) (V : I → JumpTest) (i : I) :
    knots a b (V i) ⊆ region a b V := subset_biUnion_of_mem (knots a b ∘ V) (mem_univ i)

lemma region_bounds (a b : ℝ) (V : I → JumpTest) {x : ℝ} (hx : x ∈ region a b V) :
    a ≤ x ∧ x < b := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact knots_bounds a b (V i) hi

def corners (K : ℝ → ℝ → ℝ) (x y u v : ℝ) :=
  (K x⁻¹ u⁻¹ - K x⁻¹ v⁻¹) - (K y⁻¹ u⁻¹ - K y⁻¹ v⁻¹)

def tally (s t : Finset ℝ) (y z : ℝ → ℝ) (K H : ℝ → ℝ → ℝ) :=
  ∑ x ∈ s, ∑ u ∈ t, H x u * corners K x (y x) u (z u)

def product (V W : I → JumpTest) (x u : ℝ) := ∑ i, (V i).eval x * (W i).eval u

theorem tally_block (hab : a ≤ b) (hcd : c ≤ d)
    (s t : Finset ℝ) (hs : ∀ x ∈ s, a ≤ x ∧ x < b) (ht : ∀ u ∈ t, c ≤ u ∧ u < d) :
    ∃ y z : ℝ → ℝ, ∀ {I : Type} [Fintype I] (V W : I → JumpTest),
      region a b V ⊆ s → region c d W ⊆ t → ∀ K : ℝ → ℝ → ℝ,
      (∑ i, block a b c d K (V i) (W i)) = tally s t y z K (product V W) := by
  obtain ⟨y,hy⟩ := ends_grid hab s hs
  obtain ⟨z,hz⟩ := ends_grid hcd t ht
  refine ⟨y,z,?_⟩
  intro I inst V W hV hW K
  have h1 (i : I) := hy (V i) ((region_subset a b V i).trans hV)
  have h2 (i : I) := hz (W i) ((region_subset c d W i).trans hW)
  simp only [block,h1,h2,← sum_sub_distrib,mul_sum,tally,product,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by unfold corners; ring

variable {L : Type} [Fintype L]
theorem block_congr (hab : a ≤ b) (hcd : c ≤ d)
    (V W : I → JumpTest) (P Q : L → JumpTest)
    (he : ∀ x u, a ≤ x → x < b → c ≤ u → u < d → product V W x u = product P Q x u)
    (K : ℝ → ℝ → ℝ) :
    (∑ i, block a b c d K (V i) (W i)) = ∑ l, block a b c d K (P l) (Q l) := by
  let s := region a b V ∪ region a b P
  let t := region c d W ∪ region c d Q
  have hs (x : ℝ) (hx : x ∈ s) := (mem_union.mp hx).elim
    (region_bounds a b V) (region_bounds a b P)
  have ht (u : ℝ) (hu : u ∈ t) := (mem_union.mp hu).elim
    (region_bounds c d W) (region_bounds c d Q)
  obtain ⟨y,z,hy⟩ := tally_block hab hcd s t hs ht
  rw [hy V W subset_union_left subset_union_left,hy P Q subset_union_right subset_union_right]
  exact sum_congr rfl fun x hx => sum_congr rfl fun u hu =>
    congrArg (· * _) (he x u (hs x hx).1 (hs x hx).2 (ht u hu).1 (ht u hu).2)

end
end Erdos137.Up
#print axioms Erdos137.Up.block_congr
