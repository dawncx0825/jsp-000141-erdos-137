import ScalarFrameUnitJet
import ScalarFramePred
import Mathlib.Data.Fin.Tuple.Sort

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear
open scoped Classical
noncomputable section

variable {I E : Type} {n : ℕ} [Field E] [NumberField E]

def arrange [Fintype I] (key : I → ℕ) : Fin (Fintype.card I) ≃ I :=
  let e := (Fintype.equivFin I).symm
  (Tuple.sort (key ∘ e)).trans e

theorem arrange_mono [Fintype I] (key : I → ℕ) : Monotone (key ∘ arrange key) :=
  Tuple.monotone_sort (key ∘ (Fintype.equivFin I).symm)

variable (M : I → I → 𝓞 E) (key : I → ℕ) (e : Fin n ≃ I) (he : Monotone (key ∘ e))

def depth (t : ℕ) := (univ.filter (fun i => key (e i) < t)).card

include he in
theorem depth_iff (t : ℕ) (i : Fin n) : i.val < depth key e t ↔ key (e i) < t :=
  Tuple.lt_card_lt_iff_apply_lt_of_monotone (a:=t) (j:=i) he

omit [NumberField E] in
include he in
theorem depth_eq (t : ℕ) :
    initial (fun j => M (e j)) (depth key e t) = M '' {i | key i < t} := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨e i,(depth_iff key e he t i).mp hi,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨e.symm i,(depth_iff key e he t _).mpr (by simpa),by simp⟩

theorem telescope_head (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then f (i.val+1) - f i.val else 0) = f k - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f (i+1)-f i else 0),← sum_filter]
  have h : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [h,sum_range_sub]

include he in
theorem telescope_band (f : ℕ → ℝ) (t : ℕ) :
    (∑ i : Fin n, if key (e i) = t then f (i.val+1) - f i.val else 0) =
      f (depth key e (t+1)) - f (depth key e t) := by
  have h (t : ℕ) : depth key e t ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [← sub_sub_sub_cancel_right _ _ (f 0),← telescope_head f _ (h (t+1)),
    ← telescope_head f _ (h t),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [depth_iff key e he]
  split_ifs <;> first | omega | ring

def sectionDim (S : Set (I → 𝓞 E)) (t : ℕ) : ℝ :=
  finrank E (↥(fieldSpan S ⊓ fieldSpan (M '' {i | key i < t})))

include he in
theorem grouped_sum (S : ℕ → Set (I → 𝓞 E)) (N t : ℕ) :
    (∑ i : Fin n, if key (e i) = t then pivotSum (fun j => M (e j)) S N i else 0) =
    ∑ k ∈ Finset.range N, (sectionDim M key (S (k+1)) (t+1) -
      sectionDim M key (S (k+1)) t) := by
  let f (k d : ℕ) : ℝ := finrank E (↥(fieldSpan (S (k+1)) ⊓
    fieldSpan (initial (fun j => M (e j)) d)))
  calc
    _ = ∑ i : Fin n, ∑ k ∈ Finset.range N, if key (e i) = t then
        f k (i.val+1) - f k i.val else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : key (e i) = t <;> simp [h,pivotSum,f]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [telescope_band key e he (f k)]
      unfold f
      rw [depth_eq M key e he,depth_eq M key e he]
      rfl

end
end Erdos137.Scalar.Frame.Polar
