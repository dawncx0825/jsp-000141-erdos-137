import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos137.PrimeSplit
open Finset
open scoped Classical
noncomputable section

/-- Logarithms of a disjoint pattern translated to the nonnegative axis. -/
structure Pattern (I : Type) where
  start : I → ℝ
  len : I → ℝ
  nn : ∀ i, 0 ≤ start i
  pos : ∀ i, 0 < len i
  sep : ∀ i j, i ≠ j → start i + len i ≤ start j ∨ start j + len j ≤ start i

namespace Pattern
variable {I : Type} (A : Pattern I)

theorem packed (S : Finset I) (x y : ℝ) (h : x ≤ y)
    (hl : ∀ i ∈ S, x ≤ A.start i) (hr : ∀ i ∈ S, A.start i + A.len i ≤ y) :
    ∑ i ∈ S, A.len i ≤ y-x := by
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simpa using sub_nonneg.mpr h
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image A.start hn
    have hle : ∀ i ∈ S.erase j, A.start i + A.len i ≤ A.start j := by
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      exact (A.sep i j hne).resolve_right (by linarith [hmax i hi,A.pos j])
    have hb := ih (S.erase j) (erase_ssubset hj) _ (hl j hj)
      (fun i hi => hl i (mem_erase.mp hi).2) hle
    rw [← add_sum_erase _ _ hj]
    linarith [hr j hj]

variable [Fintype I]
def before (x : ℝ) := univ.filter fun i => A.start i < x
def used (x : ℝ) := ∑ i ∈ A.before x, A.len i
def shrink (x : ℝ) := x-A.used x
def boundary (x : ℝ) := ∀ i, A.start i < x → A.start i + A.len i ≤ x
def free (x : ℝ) := ∀ i, x < A.start i ∨ A.start i + A.len i ≤ x
def landing (c : ℝ) := c + ∑ i ∈ univ.filter (fun i => A.shrink (A.start i) ≤ c), A.len i

omit [Fintype I] in
theorem start_boundary (i : I) : A.boundary (A.start i) := by
  intro j hj
  have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hj
  exact (A.sep j i hne).resolve_right (by linarith [A.pos i])

omit [Fintype I] in
theorem free_boundary {x : ℝ} (hx : A.free x) : A.boundary x :=
  fun i hi => (hx i).resolve_left (not_lt.mpr hi.le)

theorem used_bound {x : ℝ} (hx : A.boundary x) (h : 0 ≤ x) : 0 ≤ A.shrink x := by
  have hb := A.packed (A.before x) 0 x h (fun i _ => A.nn i)
    (fun i hi => hx i (mem_filter.mp hi).2)
  rw [sub_zero] at hb
  exact sub_nonneg.mpr hb

theorem shrink_mono {x y : ℝ} (h : x ≤ y) (hy : A.boundary y) :
    A.shrink x ≤ A.shrink y := by
  have hs : A.before x ⊆ A.before y := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩
  have hb := A.packed (A.before y \ A.before x) x y h
    (fun i hi => le_of_not_gt fun hg => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨mem_univ _,hg⟩))
    (fun i hi => hy i (mem_filter.mp (mem_sdiff.mp hi).1).2)
  unfold shrink used
  linarith [sum_sdiff hs (f:=A.len)]

theorem shrink_strict {x : ℝ} (hx : A.free x) {i : I} (hi : x < A.start i) :
    A.shrink x < A.shrink (A.start i) := by
  let S := univ.filter fun j => x < A.start j
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image A.start ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hle := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  refine lt_of_lt_of_le ?_ (A.shrink_mono hle (A.start_boundary i))
  have he : A.before (A.start j) = A.before x := by
    ext k
    simp only [before,mem_filter,mem_univ,true_and]
    constructor
    · intro hk
      rcases hx k with h|h
      · exact (hk.not_ge (hmin k (mem_filter.mpr ⟨mem_univ _,h⟩))).elim
      · linarith [A.pos k]
    · exact fun hk => hk.trans (mem_filter.mp hj).2
  unfold shrink used
  rw [he]
  exact sub_lt_sub_right (mem_filter.mp hj).2 _

theorem landing_exact {x c : ℝ} (hx : A.free x) (hc : c ≤ A.shrink x)
    (hs : ∀ i, A.shrink (A.start i) ≤ A.shrink x → A.shrink (A.start i) ≤ c) :
    x = A.landing c + (A.shrink x - c) := by
  have he : univ.filter (fun i => A.shrink (A.start i) ≤ c) = A.before x := by
    ext i
    simp only [before,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rcases hx i with hi|hi
      · exact ((A.shrink_strict hx hi).not_ge (h.trans hc)).elim
      · linarith [A.pos i]
    · exact fun hi => hs i (A.shrink_mono hi.le (A.free_boundary hx))
  unfold landing
  rw [he]
  unfold shrink used
  ring

end Pattern
end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.Pattern.landing_exact
