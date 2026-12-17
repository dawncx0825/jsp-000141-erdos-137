import UpGrid
import ShiftPairResponse

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory Real
open scoped Classical
noncomputable section

/-- Endpoints for the elementary slots. We keep 1 in the set even
when the first marked slot begins later. -/
structure Mesh (b : ℝ) where
  s : Finset ℝ
  start : 1 ∈ s
  ge : ∀ x ∈ s, 1 ≤ x
  right : ℝ → ℝ
  lt : ∀ x ∈ s, x < right x
  top : ∀ x ∈ s, right x ≤ b
  apart : ∀ x ∈ s, ∀ z ∈ s, x < z → right x ≤ z
  telescope : ∀ f : ℝ → ℝ, ∀ r ∈ s, f r - f b =
    ∑ x ∈ s, if r ≤ x then f x - f (right x) else 0

theorem mesh_exists {b : ℝ} (s : Finset ℝ) (hs : 1 ∈ s)
    (h : ∀ x ∈ s, 1 ≤ x ∧ x < b) : ∃ m : Mesh b, m.s = s := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp at hs
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hb := h a (mem_insert_self ..)
    by_cases hh : 1 ∈ s
    · obtain ⟨m,hm⟩ := ih hh (fun x hx => ⟨(h x (mem_insert_of_mem hx)).1,ha x hx⟩)
      subst s
      refine ⟨⟨_,hs,fun x hx => (h x hx).1,fun x => if x = a then b else m.right x,
        ?_,?_,?_,?_⟩,rfl⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|h'
        · simpa using hb.2
        rw [if_neg (ha x h').ne]
        exact m.lt _ h'
      · intro x hx
        rcases mem_insert.mp hx with rfl|h'
        · simp
        rw [if_neg (ha x h').ne]
        exact (m.top _ h').trans hb.2.le
      · intro x hx z hz hl
        rcases mem_insert.mp hx with rfl|h'
        · rcases mem_insert.mp hz with rfl|hz'
          · exact hl.false.elim
          exact (not_lt.mpr (ha z hz').le hl).elim
        rw [if_neg (ha x h').ne]
        rcases mem_insert.mp hz with rfl|hz'
        · exact m.top _ h'
        exact m.apart _ h' _ hz' hl
      · intro f r hr
        simp only [sum_insert hn,if_true]
        have he : (∑ x ∈ m.s, if r ≤ x then f x - f (if x=a then b else m.right x) else 0) =
            ∑ x ∈ m.s, if r ≤ x then f x - f (m.right x) else 0 :=
          sum_congr rfl fun x hx => by rw [if_neg (ha x hx).ne]
        rw [he]
        rcases mem_insert.mp hr with rfl|hr'
        · rw [if_pos le_rfl,sum_eq_zero (fun x hx => if_neg (ha x hx).not_ge),add_zero]
        rw [if_pos (ha r hr').le,← m.telescope f r hr']
        ring
    have he : 1 = a := (mem_insert.mp hs).resolve_right hh
    have hem : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      (ha x hx).not_ge (he.ge.trans (h x (mem_insert_of_mem hx)).1)
    subst a
    subst s
    exact ⟨⟨_,hs,fun x hx => (h x hx).1,fun _ => b,by simpa using hb.2,
      by simp,by simp,by simp⟩,rfl⟩

namespace Mesh
variable {b : ℝ} (m : Mesh b) (J : JumpTest)

theorem stable (h : knots 1 b J ⊆ m.s) {x : ℝ} (hx : x ∈ m.s)
    {y : ℝ} (hl : x ≤ y) (hr : y < m.right x) : J.eval y = J.eval x := by
  have hy := hr.trans_le (m.top x hx)
  rw [J.eval_eq hy.le,J.eval_eq (hl.trans hy.le)]
  refine sum_congr rfl fun i hi => ?_
  have he : J.pos i ≤ y ↔ J.pos i ≤ x := by
    refine ⟨fun ht => ?_,fun ht => ht.trans hl⟩
    by_contra! hn
    have hk : J.pos i ∈ knots 1 b J := mem_filter.mpr
      ⟨mem_image.mpr ⟨i,hi,max_eq_right ((m.ge x hx).trans hn.le)⟩,ht.trans_lt hy⟩
    exact hr.not_ge ((m.apart x hx _ (h hk) hn).trans ht)
  simp only [he]

theorem split (f : ℝ → ℝ) (hf : ∀ z, 1 ≤ z → z ≤ b → IntervalIntegrable f volume 1 z) :
    (∫ u in (1:ℝ)..b, f u) = ∑ x ∈ m.s, ∫ u in x..m.right x, f u := by
  have hb := (m.ge _ m.start).trans ((m.lt _ m.start).le.trans (m.top _ m.start))
  have h := m.telescope (fun z => -(∫ u in (1:ℝ)..z, f u)) 1 m.start
  simp only [intervalIntegral.integral_same,neg_zero,zero_sub,neg_neg] at h
  rw [h]
  refine sum_congr rfl fun x hx => ?_
  rw [if_pos (m.ge x hx)]
  have hi := hf _ (m.ge _ hx) ((m.lt _ hx).le.trans (m.top _ hx))
  have hj := hf _ ((m.ge _ hx).trans (m.lt _ hx).le) (m.top _ hx)
  have he := intervalIntegral.integral_add_adjacent_intervals hi (hi.symm.trans hj)
  linarith only [he]

end Mesh
end
end Erdos137.Up
#print axioms Erdos137.Up.mesh_exists
#print axioms Erdos137.Up.Mesh.stable
#print axioms Erdos137.Up.Mesh.split
