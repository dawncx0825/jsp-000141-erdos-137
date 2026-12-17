import UpCells

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Shift.Band Erdos137.Relative MeasureTheory Finset
open scoped Classical
noncomputable section

theorem split_cell {X : ℕ} (hX : 1 ≤ X) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 1 (X:ℝ)) :
    (∫ u in (1:ℝ)..(X:ℝ), f u) = ∑ c : Cell X, ∫ u in left c..right c, f u := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hi (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ X) :
      IntervalIntegrable f volume a b :=
    hf.mono_set (by rw [Set.uIcc_of_le hab,Set.uIcc_of_le hx]; exact Set.Icc_subset_Icc ha hb)
  have hb (j : ℕ) (hj : j ∈ Ico 1 X) : 1 ≤ (j:ℝ) ∧ ((j:ℝ)+1) ≤ X := by
    have h := mem_Ico.mp hj
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast (show j+1 ≤ X from h.2)⟩
  have he := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun i => (i:ℝ))
    hX (fun j hj => hi _ _ (hb _ (mem_Ico.mpr hj)).1 (by push_cast; linarith)
      (by simpa using (hb _ (mem_Ico.mpr hj)).2))
  rw [Nat.cast_one] at he
  rw [← he]
  unfold left right
  rw [sum_cells (fun j b => ∫ u in (if b then (j:ℝ) else 1/cellCut j)..
      (if b then 1/cellCut j else (j:ℝ)+1), f u)]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hl,hr⟩ := hb j hj
  obtain ⟨h1,h2⟩ := Band.split (X:=X) (⟨j,hj⟩,true)
  simp only [Nat.cast_add,Nat.cast_one,Bool.false_eq_true,ite_false,ite_true]
  conv_rhs => rw [add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _ hl h1 (h2.trans hr))
    (hi _ _ (hl.trans h1) h2 hr)).symm

end
end Erdos137.Up
#print axioms Erdos137.Up.split_cell
