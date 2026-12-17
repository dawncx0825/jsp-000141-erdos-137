import Mathlib.Data.Fintype.BigOperators
import UpChebRealGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos137.PrimeSplit
open Finset
open scoped Classical
noncomputable section

namespace Pattern
variable {J : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    (A : ∀ j, Pattern (I j))

def common : Cuts where
  points := insert 0 (univ.biUnion fun j =>
    univ.image (fun i => (A j).shrink ((A j).start i)))
  zero := mem_insert_self _ _
  nn := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact le_rfl
    obtain ⟨j,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact (A j).used_bound ((A j).start_boundary i) ((A j).nn i)

theorem common_contains (j : J) (i : I j) :
    (A j).shrink ((A j).start i) ∈ (common A).points :=
  mem_insert_of_mem (mem_biUnion.mpr
    ⟨j,mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)

theorem common_lt {R : ℝ} (hr : 0 < R) (hs : ∀ j i, (A j).start i < R) :
    ∀ x ∈ (common A).points, x < R := by
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hr
  obtain ⟨j,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact lt_of_le_of_lt (sub_le_self _ (sum_nonneg fun k _ => ((A j).pos k).le)) (hs j i)

theorem first_row {R : ℝ} (hr : 0 < R) (hs : ∀ j i, (A j).start i < R)
    (j : J) {x : ℝ} (hx : 0 ≤ x) (hu : x < R + ∑ i, (A j).len i) :
    (∃ i, (A j).start i ≤ x ∧ x < (A j).start i + (A j).len i) ∨
    ∃ c : (common A).points, (A j).landing c ≤ x ∧
        x < (A j).landing c + (common A).width (common_lt A hr hs) c := by
  by_cases hf : (A j).free x
  · have hlow := (A j).used_bound ((A j).free_boundary hf) hx
    have hhigh : (A j).shrink x < R := by
      rcases lt_or_ge x R with h|h
      · exact lt_of_le_of_lt (sub_le_self _ (sum_nonneg fun k _ => ((A j).pos k).le)) h
      have he : (A j).before x = univ := by
        ext i
        simp [before,(hs j i).trans_le h]
      unfold shrink used
      rw [he]
      linarith
    obtain ⟨c,hc,hc',hle⟩ := (common A).locate (common_lt A hr hs) hlow hhigh
    have he := (A j).landing_exact hf hc (fun i => hle _ (common_contains A j i))
    right
    refine ⟨c,?_,?_⟩
    · linarith
    · unfold Cuts.width
      linarith
  · left
    unfold free at hf
    push Not at hf
    exact hf

end Pattern

/-- A family of independent positive runs fills a single remaining interval. -/
theorem stack {I : Type} (s : Finset I) (w : I → ℝ) :
    ∃ b : I → ℝ, ∀ x : ℝ, 0 ≤ x → x < ∑ i ∈ s, w i →
      ∃ i ∈ s, b i ≤ x ∧ x < b i + w i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun x hx hu => (hx.not_gt (by simpa using hu)).elim⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨Function.update b i (∑ j ∈ s, w j),?_⟩
    intro x hx hu
    rw [sum_insert hi] at hu
    rcases lt_or_ge x (∑ j ∈ s, w j) with hl|hl
    · obtain ⟨j,hj,hjx⟩ := hb x hx hl
      have hji : j ≠ i := by rintro rfl; contradiction
      exact ⟨j,mem_insert_of_mem hj,by rw [Function.update_of_ne hji]; exact hjx⟩
    · exact ⟨i,mem_insert_self _ _,by rw [Function.update_self]; exact ⟨hl,by linarith⟩⟩


namespace Pattern
variable {J : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    (A : ∀ j, Pattern (I j)) {R : ℝ} (hr : 0 < R) (hs : ∀ j i, (A j).start i < R)
    (j : J) {F : Type} [Fintype F] (w : F → ℝ)

abbrev Slots := I j ⊕ ↥(common A).points ⊕ F

def lengths : Slots (F:=F) A j → ℝ :=
  Sum.elim (A j).len (Sum.elim ((common A).width (common_lt A hr hs)) w)

def locations (b : F → ℝ) : Slots (F:=F) A j → ℝ :=
  Sum.elim (A j).start (Sum.elim (fun c => (A j).landing c)
    (fun i => R + (∑ k, (A j).len k) + b i))

theorem lengths_total :
    (∑ i, lengths A hr hs j w i) = R + (∑ k, (A j).len k) + ∑ i, w i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [lengths,Sum.elim_inl,Sum.elim_inr]
  rw [(common A).total (common_lt A hr hs)]
  ring

theorem assemble {P : ℝ}
    (hp : P = R + (∑ k, (A j).len k) + ∑ i, w i) :
    ∃ b : F → ℝ, ∀ x ∈ Set.Ico 0 P, ∃ i, locations (R:=R) A j b i ≤ x ∧
      x < locations (R:=R) A j b i + lengths A hr hs j w i := by
  obtain ⟨b,hb⟩ := stack univ w
  refine ⟨b,?_⟩
  rintro x ⟨hx,hx'⟩
  rcases lt_or_ge x (R + ∑ k, (A j).len k) with h|h
  · rcases first_row A hr hs j hx h with ⟨i,hi⟩|⟨c,hc⟩
    · exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr (Sum.inl c),hc⟩
  · obtain ⟨i,_,hl,hu⟩ := hb (x - (R + ∑ k, (A j).len k))
      (sub_nonneg.mpr h) (by linarith)
    refine ⟨Sum.inr (Sum.inr i),?_⟩
    simp only [locations,lengths,Sum.elim_inr]
    constructor <;> linarith

end Pattern
end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.Pattern.assemble
#print axioms Erdos137.PrimeSplit.Pattern.lengths_total
