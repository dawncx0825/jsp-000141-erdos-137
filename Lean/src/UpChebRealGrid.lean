import UpChebRealCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos137.PrimeSplit
open Finset
open scoped Classical
noncomputable section

structure Cuts where
  points : Finset ℝ
  zero : 0 ∈ points
  nn : ∀ x ∈ points, 0 ≤ x

namespace Cuts
variable (C : Cuts) {R : ℝ} (hR : ∀ x ∈ C.points, x < R)

def right (c : ℝ) := (insert R C.points).filter fun x => c < x

include hR in
theorem right_ne (c : C.points) : (C.right (R:=R) c).Nonempty :=
  ⟨R,mem_filter.mpr ⟨mem_insert_self _ _,hR _ c.prop⟩⟩

def stop (c : C.points) := (C.right (R:=R) c).min' (C.right_ne hR c)
def width (c : C.points) := C.stop hR c - c.val

theorem stop_mem (c : C.points) : C.stop hR c ∈ insert R C.points ∧ c.val < C.stop hR c :=
  mem_filter.mp (min'_mem _ (C.right_ne hR c))

theorem pos (c : C.points) : 0 < C.width hR c := sub_pos.mpr (C.stop_mem hR c).2

theorem stop_le (c : C.points) {x : ℝ} (hx : x ∈ insert R C.points) (h : c.val < x) :
    C.stop hR c ≤ x := min'_le _ x (mem_filter.mpr ⟨hx,h⟩)

include hR in
theorem locate {x : ℝ} (hx : 0 ≤ x) (hx' : x < R) :
    ∃ c : C.points, c.val ≤ x ∧ x < C.stop hR c ∧
      ∀ y ∈ C.points, y ≤ x → y ≤ c.val := by
  let P := C.points.filter (fun z => z ≤ x)
  obtain ⟨c,hc,hm⟩ := P.exists_max_image id ⟨0,mem_filter.mpr ⟨C.zero,hx⟩⟩
  obtain ⟨hc,hcx⟩ := mem_filter.mp hc
  let d : C.points := ⟨c,hc⟩
  refine ⟨d,hcx,?_,fun y hy hy' => hm y (mem_filter.mpr ⟨hy,hy'⟩)⟩
  obtain ⟨he,hl⟩ := C.stop_mem hR d
  rcases mem_insert.mp he with h|h
  · exact h.symm ▸ hx'
  · exact lt_of_not_ge fun hle => hl.not_ge (hm _ (mem_filter.mpr ⟨h,hle⟩))

theorem stop_inj : Function.Injective (C.stop hR) := by
  intro c d he
  apply Subtype.ext
  rcases lt_trichotomy c.val d.val with h|h|h
  · exact ((C.stop_mem hR d).2.not_ge (he ▸ C.stop_le hR c
      (mem_insert_of_mem d.prop) h)).elim
  · exact h
  · exact ((C.stop_mem hR c).2.not_ge (he.symm ▸ C.stop_le hR d
      (mem_insert_of_mem c.prop) h)).elim

theorem total : ∑ c, C.width hR c = R := by
  let T := insert R (C.points.erase 0)
  have hr : R ∉ C.points := fun hm => (lt_irrefl _ (hR R hm))
  have hR' : R ∉ C.points.erase 0 := fun hm => hr (mem_of_mem_erase hm)
  have he : univ.image (C.stop hR) = T := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨c,_,rfl⟩ := mem_image.mp hz
      obtain ⟨hm,hc⟩ := C.stop_mem hR c
      rcases mem_insert.mp hm with h | h
      · rw [h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨(lt_of_le_of_lt (C.nn _ c.prop) hc).ne',h⟩)
    · unfold T
      rw [card_insert_of_notMem hR',card_erase_add_one C.zero,
        card_image_of_injective _ (C.stop_inj hR),card_univ,Fintype.card_coe]
  have hs : ∑ c, C.stop hR c = ∑ z ∈ T, z := by
    rw [← he,sum_image (C.stop_inj hR).injOn]
  unfold width
  rw [sum_sub_distrib,hs,Finset.sum_coe_sort (s:=C.points) (f:=fun x : ℝ => x)]
  unfold T
  rw [sum_insert hR',← add_sum_erase _ _ C.zero]
  ring

end Cuts
end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.Cuts.total
